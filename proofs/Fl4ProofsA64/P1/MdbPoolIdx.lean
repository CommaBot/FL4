/-
P1 (aarch64, gen 134): **`PoolIdx` and `PoolNamed` across the pool-cap deletion** (Architect ruling of gen 134,
item 1; crates/fl4-core/src/arch/aarch64/vspace.rs 551–570, 1194–1228).

MdbPoolN's **`PoolIdx`** (ruled case fact, form (b): an `AsidPool p base` cap of `OS` has `base >>> 9 < 128`, and a
table entry `i < 128` holding a nonzero `p` is entry `base >>> 9`) and its frame lemma `PoolIdx.of_frame` (base kept,
table words kept or zero, every `AsidPool` cap after one before: deletion, copies, moves, Assign); MakePool by
MdbPoolA's `vspace.makePool.finEI` / `vspace.decode.makePoolLI` / `syscall.decode_invocation.makePoolLI` (post
`ArmQI` = `ArmQ` with `PoolIdx` carried; MdbPoolN's `PoolPost.poolIdx`).

* Assign: **`AsgPost.poolIdx`** (table words kept, every cap kept or a VSpace root cap), the arm
  **`syscall.decode_invocation.assignQI`** (to `ArmQI` at the decode's own heap and slots).
* `delete_asid_pool`: **`set_asid_table.poolIdx0`**, **`vspace.delete_asid_pool.poolIdx`**, **`fin_pool.poolIdx`**
  (any finality; MdbPoolDel's zero-write frame `set_asid_table.zeroF`).
* `PoolNamed` across the final pool cap's `empty_slot` (the gen-132 finding): **`vspace.delete_asid_pool.gone`** (from
  `PoolIdx` at the start: afterwards no table entry holds the deleted pool, if nonzero: the only candidate entry
  `base >>> 9` is read and, if it holds the pool, zeroed), **`fin_pool.gone`** (`finalise_cap_object` of a final
  `AsidPool` cap: `PoolKeep`, the caps and the base kept, and no entry holds the pool; (gen 144) its body moved to
  **`fin_pool.goneT`**, which also exports the table words kept or zero), **`PoolNamed.of_gone`** (a
  step keeping the base, the table words and every `OS` cap but the emptied slot's keeps `PoolNamed`, when no entry
  holds that slot's pool) and **`cdt.empty_slot.poolNamed`** (`empty_slot` of the pool cap's slot with a `ClOK`
  cleanup under `JV`: QueueVsKeep's `cdt.empty_slot.fw` / `vk`, MdbVUZ's `capsJ`).

Named premises: none. Case facts: **`PoolIdx`** (ruled, gen 134 item 1, form (b)).
-/
import Fl4ProofsA64.P1.MdbPoolDel
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt : Set U64} {Z : U64 → Nat} {Ac U : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS Vc Ub Pt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

/-! ## Assign -/

/-- `PoolIdx` after Assign: the table words are kept, and an `AsidPool` cap is no VSpace root cap. -/
theorem AsgPost.poolIdx {s s' : S} (Ap : AsgPost st H OS s s')
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hPI : PoolIdx st OS s) :
    PoolIdx st OS s' := by
  refine PoolIdx.of_frame Ap.ksb (fun j => Or.inl (Ap.tab hvr j)) (fun y hy p b hc => ⟨y, hy, ?_⟩) hPI
  rcases Ap.cap y hy with e | ⟨-, hK⟩
  · rw [← e, hc]
  · rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [hc] at h <;> cases h

/-- **The `AsidPool` arm of `decode_invocation` at ASIDPool Assign to `ArmQI`** (MdbArmQ's `assignQ` with
`AsgPost.poolIdx`). -/
theorem syscall.decode_invocation.assignQI {s : S} {pptr abase : U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.AsidPool pptr abase) extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (Y : SymL st H Cs s) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hPO : PoolOff st H Cs OS s) (a : A) {lbl : U64}
    (hl : lbl = fl4_abi.label.ARMASIDPoolAssign) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot (.AsidPool pptr abase) blk call don fp buf extra ⦃ r s' _ =>
      ArmQI st H Cs OS Vc ia ie s s' ⦄ :=
  WP.spec_mono (syscall.decode_invocation.assignLW D P B Y hPO a hl len blk call don fp buf) fun _ h =>
    ⟨H, OS, h.1.1, h.1.2, ⟨Ac, h.2.1⟩, h.2.2.vcCap, fun _ => h.2.2.poolOff hvr hPO, h.2.2.poolNamed hvr,
      fun _ => h.2.2.poolIdx hvr⟩

/-! ## `delete_asid_pool` -/

/-- **The zero table write keeps `PoolIdx`** (MdbPoolDel's `set_asid_table.zeroF`). -/
theorem set_asid_table.poolIdx0 (hO : OSOK T Ω Sg OS) {s : S}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hi : U64) : vspace.set_asid_table st s hi 0#u64 ⦃ s1 => PoolIdx st OS s → PoolIdx st OS s1 ⦄ :=
  WP.spec_mono (set_asid_table.zeroF hO hvr hkw hi) fun _ h =>
    PoolIdx.of_frame h.1 h.2.1 fun y hy p b hc => ⟨y, hy, by rw [← h.2.2 y hy, hc]⟩

/-- **`delete_asid_pool` keeps `PoolIdx`.** -/
theorem vspace.delete_asid_pool.poolIdx (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) {s : S}
    (a : A) (base pool : U64) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) :
    vspace.delete_asid_pool st ar s a base pool ⦃ r => PoolIdx st OS s → PoolIdx st OS r.1 ⦄ :=
  vspace.delete_asid_pool.q (Q := fun s1 => PoolIdx st OS s → PoolIdx st OS s1) hA s a base pool (fun h => h)
    (set_asid_table.poolIdx0 hO hvr hkw)

/-- **An ASID-pool cap's finalisation keeps `PoolIdx`** (any finality). -/
theorem fin_pool.poolIdx (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) {s : S} (a : A)
    (ptr base : U64) (fin : Bool) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64) :
    objects.finalise_cap_object st ar s a (.AsidPool ptr base) fin ⦃ r =>
      PoolIdx st OS s → PoolIdx st OS r.2.1 ⦄ := by
  unfold objects.finalise_cap_object
  dsimp only
  split
  · refine WP.spec_bind (vspace.delete_asid_pool.poolIdx hA hO a base ptr hvr hkw) ?_
    rintro ⟨s1, a1⟩ w1
    exact (WP.spec_ok _).2 w1
  · exact (WP.spec_ok _).2 id

/-! ## `PoolNamed` across the final pool cap's `empty_slot` -/

/-- **After `delete_asid_pool base pool` no table entry holds `pool`** (when nonzero), from `PoolIdx`'s clause for
the cap `AsidPool pool base` at the start; with the zero write's frame (`set_asid_table.zeroF`). -/
theorem vspace.delete_asid_pool.gone (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) {s : S}
    (a : A) (base pool : U64) (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt)
    (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hI : ∀ i : U64, i.val < 128 → L.mem s (wa (L.ksb s) (AtOff i)) = pool → pool ≠ 0#u64 →
      i.val = base.val >>> 9) :
    vspace.delete_asid_pool st ar s a base pool ⦃ r => L.ksb r.1 = L.ksb s ∧
      (∀ j, L.mem r.1 (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) ∨
        L.mem r.1 (wa (L.ksb s) (AtOff j)) = 0#u64) ∧ (∀ y ∈ OS, capA st r.1 y = capA st s y) ∧
      ∀ j, L.mem r.1 (wa (L.ksb s) (AtOff j)) = pool → pool = 0#u64 ⦄ := by
  have hS : P0.StoreTotal st := L.total
  have hal : ∀ j, Aligned (wa (L.ksb s) (AtOff j)) := fun j => hvr.al _ (Or.inr (asW_at _ j))
  have hAv : ∀ j, (wa (L.ksb s) (AtOff j)).val = (L.ksb s).val + (AtOff j).val := fun j => by
    have := (AtOff.v j).2.1; exact wadd_val (by omega)
  have h9 : vspace.ASID_LOW_BITS.val < 64 := by simp
  have hi0 : (⟨base.bv >>> vspace.ASID_LOW_BITS.val⟩ : U64).val = base.val >>> 9 := by
    show (base.bv >>> vspace.ASID_LOW_BITS.val).toNat = _
    rw [BitVec.toNat_ushiftRight, vspace.ASID_LOW_BITS.val_eq]; rfl
  have hat := PoolIdx.at_eq hI hi0
  unfold vspace.delete_asid_pool
  rw [CapRt.shr_u64_eq _ _ h9, bind_ok, vspace.asid_table.eq, bind_ok]
  split
  · rename_i hne
    have hne' : L.mem s (wa (L.ksb s) (AtOff ⟨base.bv >>> vspace.ASID_LOW_BITS.val⟩)) ≠ pool := by
      simpa using hne
    refine (WP.spec_ok _).2 ⟨rfl, fun j => Or.inl rfl, fun _ _ => rfl, fun j hj => ?_⟩
    by_contra hp
    exact hne' (by rw [← hat j hj hp]; exact hj)
  refine WP.spec_bind (P0.vspace.delete_asid_pool_loop.p0 st ar s a base pool 0#u64 hS hA) fun a1 _ => ?_
  rw [bind_ok]
  have w0 := set_asid_table.zeroF hO hvr hkw ⟨base.bv >>> vspace.ASID_LOW_BITS.val⟩
  rw [vspace.set_asid_table.eq] at w0
  have w1 := (WP.spec_ok _).1 w0
  rw [vspace.set_asid_table.eq, bind_ok]
  step with sched.cur_thread.spec as ⟨ct, _⟩
  refine WP.spec_mono (vspace.set_vm_root.same hA _ a1 ct) fun r e => ?_
  rw [e]
  refine ⟨w1.1, w1.2.1, w1.2.2, fun j hj => ?_⟩
  by_contra hp
  by_cases ej : AtOff j = AtOff ⟨base.bv >>> vspace.ASID_LOW_BITS.val⟩
  · rw [ej, L.mem_wr_same (hal _)] at hj
    exact hp hj.symm
  · rw [L.mem_wr_ne (hal _) (hal j) (fun h => ej (UScalar.eq_of_val_eq (by rw [hAv, hAv] at h; omega)))] at hj
    exact ej (hat j hj hp)

/-- (gen 144) **`fin_pool.gone` with the table frame** (its body, moved): also every table word kept or zero. -/
theorem fin_pool.goneT (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) {s : S} (a : A) {x ptr base : U64}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hPI : PoolIdx st OS s) (hx : x ∈ OS) (hcx : capA st s x = .AsidPool ptr base) :
    objects.finalise_cap_object st ar s a (.AsidPool ptr base) true ⦃ r =>
      r.1 = (.Null, .Null) ∧ PoolKeep st H Cs OS s r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧
        (∀ j, L.mem r.2.1 (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)) ∨
          L.mem r.2.1 (wa (L.ksb s) (AtOff j)) = 0#u64) ∧
        (∀ y ∈ OS, capA st r.2.1 y = capA st s y) ∧
        ∀ j, L.mem r.2.1 (wa (L.ksb s) (AtOff j)) = ptr → ptr = 0#u64 ⦄ := by
  unfold objects.finalise_cap_object
  dsimp only
  split
  · refine WP.spec_bind (vspace.delete_asid_pool.gone hA hO a base ptr hvr hkw (hPI.get hx hcx).2) ?_
    rintro ⟨s1, a1⟩ ⟨k1, t1, c1, g1⟩
    exact (WP.spec_ok _).2 ⟨rfl, poolKeep_of k1 t1 c1, k1, t1, c1, g1⟩
  · simp_all

/-- **A final `AsidPool` cap's finalisation**: `(Null, Null)`, `PoolKeep`, the base and every `OS` cap kept, and
no table entry holds the pool (if nonzero), from `PoolIdx` and the cap's `OS` slot. -/
theorem fin_pool.gone (hA : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) {s : S} (a : A) {x ptr base : U64}
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64)
    (hPI : PoolIdx st OS s) (hx : x ∈ OS) (hcx : capA st s x = .AsidPool ptr base) :
    objects.finalise_cap_object st ar s a (.AsidPool ptr base) true ⦃ r =>
      r.1 = (.Null, .Null) ∧ PoolKeep st H Cs OS s r.2.1 ∧ L.ksb r.2.1 = L.ksb s ∧
        (∀ y ∈ OS, capA st r.2.1 y = capA st s y) ∧
        ∀ j, L.mem r.2.1 (wa (L.ksb s) (AtOff j)) = ptr → ptr = 0#u64 ⦄ :=
  WP.spec_mono (fin_pool.goneT (Cs := Cs) hA hO a hvr hkw hPI hx hcx) fun _ ⟨e, k, b, _, c, g⟩ => ⟨e, k, b, c, g⟩

/-- **`PoolNamed` across a step emptying the slot `x`** whose pool no table entry holds: the base, the table words
and every other `OS` cap kept. -/
theorem PoolNamed.of_gone {s s' : S} {x pool base : U64} (hk : L.ksb s' = L.ksb s)
    (ht : ∀ j, L.mem s' (wa (L.ksb s) (AtOff j)) = L.mem s (wa (L.ksb s) (AtOff j)))
    (hc : ∀ y ∈ OS, y ≠ x → capA st s' y = capA st s y) (hcx : capA st s x = .AsidPool pool base)
    (hg : ∀ j, L.mem s (wa (L.ksb s) (AtOff j)) = pool → pool = 0#u64) (hPN : PoolNamed st OS s) :
    PoolNamed st OS s' := by
  intro j
  have h0 := hPN j
  rw [vspace.asid_table.eq] at h0 ⊢
  rw [hk, ht j]
  refine (WP.spec_ok _).2 fun hne => ?_
  obtain ⟨y, hy, b, hcy⟩ := (WP.spec_ok _).1 h0 hne
  have hyx : y ≠ x := fun e => by
    rw [e, hcx] at hcy
    injection hcy with e1 _
    exact hne (by rw [← e1]; exact hg j e1.symm)
  exact ⟨y, hy, b, by rw [hc y hy hyx, hcy]⟩

/-- **`empty_slot` of the finalised pool cap's slot keeps `PoolNamed`** (a `ClOK` cleanup under `JV`; no entry holds
the slot's pool: `fin_pool.gone`). -/
theorem cdt.empty_slot.poolNamed (hP : P0.ArchTotal ar) (hO : OSOK T Ω Sg OS) {kb : U64}
    (hR : VrOK Ω Sg Scs Z OS Vc Ub kb Pt) {s0 s : S} (h : JV st T Cs Ω H Sg Rp Scs Nt Z Ac OS Vc Ub s0 s)
    (hap : IrqStApart OS (L.ksb s0)) (hm : MdbS st OS s) {a : A} {x pool base : U64} (hx : x ∈ OS)
    {cl : capability.Cap} (hcl : ClOK cl) (hk : L.ksb s = kb) (hcx : capA st s x = .AsidPool pool base)
    (hg : ∀ j, L.mem s (wa (L.ksb s) (AtOff j)) = pool → pool = 0#u64) (hPN : PoolNamed st OS s) :
    cdt.empty_slot st ar s a x cl ⦃ r => PoolNamed st OS r.1 ⦄ :=
  WP.spec_mono (WP.spec_and (cdt.empty_slot.fw hP hO h hx hcl)
    (WP.spec_and (cdt.empty_slot.vk hP hO hR h hx hcl hk) (cdt.empty_slot.capsJ hP hO h hap hm hx hcl)))
    fun _ ⟨w, v, c, _⟩ => PoolNamed.of_gone w.1 (fun j => v _ (Or.inr (by rw [← hk]; exact asW_at _ j))) c hcx hg hPN

end ST
end R
end W7

end

end Fl4ProofsA64.P1
