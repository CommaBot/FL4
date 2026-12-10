import Fl4ProofsA64.P1.S1aHiRetype

/-!
P1 (aarch64, Wave 32 slot 4, heap growth step 3): **Retype keeps the `VcTy` words of a TCB set** (`BOUND_VCPU` at offset 3664 and `RUN_VCPU` at 3672).

`untyped.decode.keepTcbWords`: for `T0 ⊆ H.tcbs`, `untyped::decode` of an `Untyped` cap keeps `wa t 3664` and `runVcpuA t` of every `t ∈ T0`. It is an instance of
`untyped.decode.keepWords` (S1aHiRetype, the generalisation of `keepVsWords` whose facts about the word set are direct hypotheses): the five facts for the TCB words are
proved here from `HeapOK` (disjoint objects), `SlotPlaced` (a slot lies in one object: a TCB's slot words are below offset 224), `NodePlaced` (a node is off every TCB),
`HeapKsOff` (a TCB is off the state block) and the source's `valid` (a TCB is off the free part of the source region).

`untyped.decode.keepVcpuWords` is the same for the VCPU object words (`VcW Vc`, a `VcTy` + `VcOK` + `VcH` instance).

Premises: `SlotPlaced H OS`, `HeapKsOff H (ksb s)` (the S1a case facts, ruled gen 132) and **`hres`** — under a RAM reset of a childless source, each `t ∈ T0` lies off the
source's region (not a chain field; the caller derives it from `S1aRetypeWordOwner`-style held caps, or restricts `T0` to the TCBs outside the region). New file only.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

local notation "wa" => core.num.U64.wrapping_add

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {OS Cs Rp Nt : Set U64} {ia ie : Nat} {A : Type _} {ar : machine.Arch A}

set_option maxHeartbeats 4000000 in
/-- **Retype keeps `BOUND_VCPU` and `RUN_VCPU` of every TCB of `T0`** (module docstring). -/
theorem untyped.decode.keepTcbWords (hA : P0.ArchTotal ar) {U Ac : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (mask : A64FrameMasks st s)
    (hsp : SlotPlaced H OS) (hK : HeapKsOff H (L.ksb s)) {T0 : Set U64} (hT0 : T0 ⊆ H.tcbs)
    (hres : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ t ∈ T0, t.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ t.val)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∀ t ∈ T0, L.mem s' (wa t 3664#u64) = L.mem s (wa t 3664#u64) ∧
        L.mem s' (runVcpuA t) = L.mem s (runVcpuA t) ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  have source : capA st s slot = .Untyped p sb fi dev := okinj ((capA_eq s slot).symm.trans cap)
  let X : Set U64 := {b | ∃ t ∈ T0, b = wa t 3664#u64 ∨ b = runVcpuA t}
  have hkw := B.ly.ksw
  -- the words of a TCB of `T0`
  have wv : ∀ t ∈ T0, ∀ k : U64, k.val < 4096 → (wa t k).val = t.val + k.val := fun t ht k hk =>
    field_val (q.tcbs t (hT0 ht)) hk
  have xs : ∀ b ∈ X, ∃ t ∈ T0, ∃ k : U64, (k.val = 3664 ∨ k.val = 3672) ∧ b = wa t k := by
    rintro b ⟨t, ht, rfl | rfl⟩
    · exact ⟨t, ht, 3664#u64, Or.inl rfl, rfl⟩
    · exact ⟨t, ht, 3672#u64, Or.inr rfl, rfl⟩
  have xval : ∀ b ∈ X, ∃ t ∈ T0, ∃ k : Nat, (k = 3664 ∨ k = 3672) ∧ b.val = t.val + k := by
    intro b hb
    obtain ⟨t, ht, k, hk, rfl⟩ := xs b hb
    exact ⟨t, ht, k.val, hk, wv t ht k (by omega)⟩
  have tcbFit : ∀ t ∈ T0, t.val + 4096 ≤ 2 ^ 64 := fun t ht => by
    have := P.heap.fits t .tcb (hT0 ht)
    simpa [HKind.bits] using this
  have disj : ∀ t ∈ T0, ∀ q' k', H q' = some k' → q' ≠ t →
      q'.val + 2 ^ k'.bits ≤ t.val ∨ t.val + 4096 ≤ q'.val := fun t ht q' k' hq' ne => by
    have := P.heap.disj q' k' t .tcb hq' (hT0 ht) ne
    simpa [HKind.bits] using this
  refine WP.spec_mono (untyped.decode.keepWords hA D P B cap mask (X := X) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a lbl len buf) ?_
  · -- aligned
    intro b hb
    obtain ⟨t, ht, k, hk, rfl⟩ := xs b hb
    exact field_aligned (q.tcbs t (hT0 ht)) (by omega) (by omega)
  · -- off the slots
    intro x hx o ho hin
    obtain ⟨t, ht, k, hk, e⟩ := xs _ hin
    obtain ⟨-, q', k', hq', h1, h2, h3, h4⟩ := hsp x hx
    have fit := P.heap.fits q' k' hq'
    have vx : (wa x o).val = x.val + o.val := wadd_val (by omega)
    have vt := wv t ht k (by omega)
    have ev := congrArg UScalar.val e
    by_cases same : q' = t
    · have ht' : H t = some .tcb := hT0 ht
      rw [← same, hq'] at ht'
      have hk' : k' = .tcb := Option.some.inj ht'
      have h3' := h3 hk'
      have es := congrArg UScalar.val same
      omega
    · have d := disj t ht q' k' hq' same
      omega
  · -- TCB words
    intro t1 k b ht1 hk hb eq
    obtain ⟨t, ht, k2, hk2, e⟩ := xs b hb
    have fit1 := P.heap.fits t1 .tcb ht1
    simp only [HKind.bits] at fit1
    have v1 : (wa t1 k).val = t1.val + k.val := field_val (q.tcbs t1 ht1) (by omega)
    have vt := wv t ht k2 (by omega)
    have ev := congrArg UScalar.val eq
    have ee := congrArg UScalar.val e
    by_cases same : t1 = t
    · subst same
      omega
    · have d := P.heap.disj t1 .tcb t .tcb ht1 (hT0 ht) same
      simp only [HKind.bits] at d
      omega
  · -- node words
    intro s1 c o b hks hc ho hb eq
    obtain ⟨t, ht, k, hk, e⟩ := xs b hb
    rw [nodeAt_of_ksb hks] at eq
    have hN := q.nodes c hc
    have vn := nodeAt_val hN ho
    have vt := wv t ht k (by omega)
    have d := hN.disj t (hT0 ht)
    have ev := congrArg UScalar.val eq
    have ee := congrArg UScalar.val e
    omega
  · -- state-block words
    intro b hb o ho eq
    obtain ⟨t, ht, k, hk, e⟩ := xs b hb
    have vt := wv t ht k (by omega)
    have vk : (wa (L.ksb s) o).val = (L.ksb s).val + o.val := wadd_val (by omega)
    have d := hK.1 t .tcb (hT0 ht) (fun z h => by cases h)
    simp only [HKind.bits] at d
    have ev := congrArg UScalar.val eq
    have ee := congrArg UScalar.val e
    omega
  · -- free part of the source region
    intro ram b hb touch
    obtain ⟨t, ht, k, hk, e⟩ := xs b hb
    have vt := wv t ht k (by omega)
    obtain ⟨⟨_, _, valid, _, _⟩, _, _⟩ := R.stz
    have off := valid slot P.src p sb fi (ram ▸ source) t .tcb (hT0 ht)
    simp only [HKind.bits] at off
    have ev := congrArg UScalar.val e
    omega
  · -- the whole region under a reset
    intro ram childless b hb touch
    obtain ⟨t, ht, k, hk, e⟩ := xs b hb
    have vt := wv t ht k (by omega)
    have off := hres ram childless t ht
    have ev := congrArg UScalar.val e
    omega
  · rintro ⟨x, s', a'⟩ keep t ht
    exact ⟨keep _ ⟨t, ht, Or.inl rfl⟩, keep _ ⟨t, ht, Or.inr rfl⟩⟩

set_option maxHeartbeats 4000000 in
/-- **Retype keeps every word of the VCPU objects of `Vc`** (the other words `VcTy` reads): an instance of `keepWords` with `X = VcW Vc`.
Premises: the start's `VcTy` (its `w` gives alignment and membership in `Ω`, its `ks` the state-block clause), `VcOK` (`os`: no VCPU word in an `OS` slot),
`VcH` (each VCPU a 4 KiB `other` object) and `hres` (under a RAM reset of a childless source every VCPU of `Vc` lies off the source's region). -/
theorem untyped.decode.keepVcpuWords (hA : P0.ArchTotal ar) {U Ac Vc Ub : Set U64}
    {s : S} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s extra slot) (B : SysL st H Cs OS ia ie s)
    (cap : obj.Slot.cap st slot s = ok (.Untyped p sb fi dev)) (mask : A64FrameMasks st s)
    (hvty : VcTy st H.tcbs Cs H.omega H H.frame H.scs H.scBits Vc Ub s)
    (hvc : VcOK H.tcbs H.scs H.scBits OS Vc Ub) (hvh : VcH H Vc)
    (hres : dev = false → cdt.ensure_no_children st s slot = ok (.Ok ()) →
      ∀ v ∈ Vc, v.val + 4096 ≤ p.val ∨ p.val + 2 ^ sb.val ≤ v.val)
    (a : A) (lbl len buf : U64) :
    untyped.decode st ar s a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) ⦄ := by
  have R := UtDecP.of_live D B.sys P cap B.ln B.vr B.ly
  obtain ⟨_, hb⟩ := R.blk
  obtain ⟨_, _, q⟩ := hb.1
  have source : capA st s slot = .Untyped p sb fi dev := okinj ((capA_eq s slot).symm.trans cap)
  have vfit : ∀ v ∈ Vc, v.val + 4096 ≤ 2 ^ 64 := fun v hv => by
    have := P.heap.fits v _ (hvh v hv)
    simpa [HKind.bits] using this
  have vval : ∀ v ∈ Vc, ∀ o : U64, o.val < 4096 → (wa v o).val = v.val + o.val := fun v hv o ho =>
    wadd_val (by have := vfit v hv; omega)
  refine WP.spec_mono (untyped.decode.keepWords hA D P B cap mask (X := {b | VcW Vc b}) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a lbl len buf) ?_
  · intro b hb
    exact (hvty.w hb).1
  · intro x hx o ho hin
    have value := wv (R.os.fit x hx) ho
    exact hvc.os _ hin ⟨x, hx, by rw [value]; omega, by rw [value]; omega⟩
  · intro t k b ht hk hb eq
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    have ne : t ≠ v := fun e => by
      have := hvh v hv
      rw [← e, ht] at this
      cases this
    have d := P.heap.disj t .tcb v (.other 12) ht (hvh v hv) ne
    simp only [HKind.bits] at d
    have v1 : (wa t k).val = t.val + k.val := field_val (q.tcbs t ht) (by omega)
    have vv := vval v hv o ho
    have ev := congrArg UScalar.val eq
    omega
  · intro s1 c o b hks hc ho hb eq
    rw [nodeAt_of_ksb hks] at eq
    exact out_ne_node (q.omega b (hvty.w hb).2.1) hc (q.nodes c hc) ho (congrArg UScalar.val eq)
  · intro b hb o ho eq
    exact hvty.ks b hb o ho eq
  · intro ram b hb touch
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    obtain ⟨⟨_, _, valid, _, _⟩, _, _⟩ := R.stz
    have off := valid slot P.src p sb fi (ram ▸ source) v (.other 12) (hvh v hv)
    simp only [HKind.bits] at off
    have vv := vval v hv o ho
    omega
  · intro ram childless b hb touch
    obtain ⟨v, hv, o, ho, h8, rfl⟩ := hb
    have off := hres ram childless v hv
    have vv := vval v hv o ho
    omega
  · rintro ⟨x, s', a'⟩ keep v hv o ho h8
    exact keep _ ⟨v, hv, o, ho, h8, rfl⟩

end Fl4ProofsA64.P1.W7.R.ST
