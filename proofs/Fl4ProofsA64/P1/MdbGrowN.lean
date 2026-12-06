/-
P1 (aarch64, gen 138): **growing `SysL`'s slot set by fresh zeroed slots** (Architect ruling R2 of 2026-11-30 03:36Z;
crates/fl4-core/src/untyped.rs `retype`, objects.rs `create_object`).

A RAM retype creating TCBs or CNodes adds cap slots: each new TCB's seven slots (offsets `32 i`, `i < 7`, below 224)
and each new CNode's `2^radix` slots. They are zero (the window was zero, `UtZeroA`; the `Tcb` creation writes from
offset 224 on, MdbUZ's `TFwL` / `create_object.tcbVL`, recorded by MdbLiveU's `DbgX`), so they hold `Null` with zero
links.

* **`FreshN st OS N s`**: the slots `N` hold `Null`, their `PREV` / `NEXT` words are 0, they are off the low
  state-block words (`A64Layout.kslo`) and off every live non-device frame object of `OS` (`FrOff`'s slot half).
* **`SysL.growN`** (the one generic lemma): `SysL H Cs OS → FreshN OS N → SysL H Cs (OS ∪ N)`. Every cap / MDB /
  naming conjunct reads `OS` only at non-null slots (the ghost `G` lists the non-null `OS` slots, `MdbLk.members`),
  or holds at `Null`: per conjunct `MdbLk.growN`, `NullLk.growN`, `KindA.growN`, `ClsA.growN`, `UtInvA.growN`,
  `MdbST.growN`, `UtRev.growN`, `ValidUntypedA.growN`, `UtZeroA.growN`, `CoverR.growN`, `ZombiesFinal.growN`,
  `KsOffA.growN`, `FrameOK.growN`, `CapInv.growN`, `LiveNamed.growN`, `A64Layout.growN`, `BufHold.growN`,
  `EptSlot.growN`, `FrOff.growN`.
* **`NewSl dev nt us aligned win`**: the new TCBs' and CNodes' slots of a RAM creation; **`UtEnd.freshN`**: they are
  `FreshN` for the kept slots `OS1` at a creation's end (TCB words from `DbgX`, CNode words from `CrtE.zero`, the
  window in the hole off the state block by `UtEnd.whR` / `reg`, the kept frames off the hole by `UtEnd.fr1` /
  `hole`; MdbLiveU's two gen-138 fields).
* Top **`untyped.decode.sysLN`**: MdbLiveU's `sysLZ` with the slot set grown to `OS1 ∪ NewSl …` at every creation's
  end (`I` read there).

Named premises: none new (MdbSysZ's [P] `A64FrameMasks`, as `sysLZ`). Case facts: none new.

(gen 142) **`untyped.decode.sysLNB`** (`sysLN`'s body, moved, over MdbLiveU's `sysLB`: `hI` also receives `UtEndB`);
`sysLN` is its projection (statement unchanged).
-/
import Fl4ProofsA64.P1.MdbLiveU
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
variable {Cs Rp Nt : Set U64}

local notation "wa" => core.num.U64.wrapping_add

namespace W7
namespace R
namespace ST

variable {OS N : Set U64}

/-! ## Fresh zeroed slots -/

/-- **Fresh zeroed slots `N` for `OS` at `s`** (module docstring). -/
structure FreshN (st : machine.Store S) [L : LawfulStore st] (OS N : Set U64) (s : S) : Prop where
  null : ∀ y ∈ N, capA st s y = .Null
  lk : ∀ y ∈ N, L.mem s (wa y 16#u64) = 0#u64 ∧ NxA st s y = 0#u64
  ks : ∀ o : U64, o.val < 224 → ∀ y ∈ N, ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32)
  fo : ∀ x ∈ OS, ∀ ptr size rights x1 x2 x3 x4, capA st s x = .Frame ptr size rights false x1 x2 x3 x4 →
    ∀ bits : U64, size.bits = ok bits → ∀ y ∈ N, y.val + 32 ≤ ptr.val ∨ ptr.val + 2 ^ bits.val ≤ y.val

theorem FreshN.empty (OS : Set U64) (s : S) : FreshN st OS ∅ s :=
  ⟨fun _ h => absurd h (Set.notMem_empty _), fun _ h => absurd h (Set.notMem_empty _),
    fun _ _ _ h => absurd h (Set.notMem_empty _), fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Set.notMem_empty _)⟩

section gen
variable {s : S}

/-- A non-null slot of `OS ∪ N` is an `OS` slot. -/
theorem FreshN.os (F : FreshN st OS N s) {y : U64} (hy : y ∈ OS ∪ N) (h : capA st s y ≠ .Null) : y ∈ OS := by
  rcases hy with hy | hy
  · exact hy
  · exact absurd (F.null y hy) h

theorem nn_key {c : capability.Cap} (h : RngKeyA c) : c ≠ .Null := fun e => RngKeyA.not_null (e ▸ h)

theorem nn_phys {c : capability.Cap} (h : physA c = true) : c ≠ .Null := fun e => by
  rw [e, physA_null] at h; cases h

theorem nn_isUt {c : capability.Cap} (h : isUtA c = true) : c ≠ .Null := fun e => by
  rw [e] at h; exact absurd h (by simp [isUtA])

theorem nn_ut {c : capability.Cap} {p b i : U64} {d : Bool} (h : c = .Untyped p b i d) : c ≠ .Null := fun e => by
  rw [e] at h; cases h

theorem nn_fr {c : capability.Cap} {ptr rights x3 x4 : U64} {size : capability.FrameSize} {d x1 x2 : Bool}
    (h : c = .Frame ptr size rights d x1 x2 x3 x4) : c ≠ .Null := fun e => by
  rw [e] at h; cases h

theorem nn_zb {c : capability.Cap} {p t n : U64} (h : c = .Zombie p t n) : c ≠ .Null := fun e => by
  rw [e] at h; cases h

/-! ## Per conjunct -/

theorem MdbLk.growN {G : List (List U64)} (h : MdbLk st OS G s) (F : FreshN st OS N s) : MdbLk st (OS ∪ N) G s :=
  ⟨h.nodup, h.ne_nil, h.chain, h.head, h.last, fun x => (h.members x).trans
    ⟨fun ⟨a, b⟩ => ⟨Or.inl a, b⟩, fun ⟨a, b⟩ => ⟨F.os a b, b⟩⟩⟩

theorem NullLk.growN (h : NullLk st OS s) (F : FreshN st OS N s) : NullLk st (OS ∪ N) s := fun x hx hn => by
  rcases hx with hx | hx
  · exact h x hx hn
  · exact F.lk x hx

theorem KindA.growN (h : KindA st OS s) (F : FreshN st OS N s) : KindA st (OS ∪ N) s :=
  ⟨fun x hx y hy kx ky e => h.kind x (F.os hx (nn_key kx)) y (F.os hy (nn_key ky)) kx ky e⟩

theorem ClsA.growN (h : ClsA st OS s) (F : FreshN st OS N s) : ClsA st (OS ∪ N) s :=
  ⟨fun x hx y hy kx ky e => h.cls x (F.os hx (nn_key kx)) y (F.os hy (nn_key ky)) kx ky e⟩

theorem UtInvA.growN {par : U64 → Option U64} (h : UtInvA st OS par s) (F : FreshN st OS N s) :
    UtInvA st (OS ∪ N) par s where
  reg x hx hp := h.reg x (F.os hx (nn_phys hp)) hp
  inc x hx p b i d hc := h.inc x (F.os hx (nn_ut hc)) p b i d hc
  noov x hx p b i d hc y hy hp := h.noov x (F.os hx (nn_ut hc)) p b i d hc y (F.os hy (nn_phys hp)) hp
  excl x hx y hy hne p b i i' d d' hc hc' :=
    h.excl x (F.os hx (nn_ut hc)) y (F.os hy (nn_ut hc')) hne p b i i' d d' hc hc'
  fib x hx p b i d hc := h.fib x (F.os hx (nn_ut hc)) p b i d hc
  drange x hx p b i d hc y hy hne hp hd := h.drange x (F.os hx (nn_ut hc)) p b i d hc y (F.os hy (nn_phys hp)) hne hp hd
  anc := h.anc

theorem MdbST.growN (h : MdbST st OS s) (F : FreshN st OS N s) : MdbST st (OS ∪ N) s := by
  obtain ⟨G, par, a, b, c, d, e, f, g⟩ := h
  exact ⟨G, par, a.growN F, b, c.growN F, d.growN F, e.growN F, f, g.growN F⟩

theorem UtRev.growN (h : UtRev st OS s) (F : FreshN st OS N s) : UtRev st (OS ∪ N) s := fun u hu hc =>
  h u (F.os hu (nn_isUt hc)) hc

theorem ValidUntypedA.growN (h : ValidUntypedA st H OS s) (F : FreshN st OS N s) : ValidUntypedA st H (OS ∪ N) s :=
  fun u hu p b i hc => h u (F.os hu (nn_ut hc)) p b i hc

theorem UtZeroA.growN (h : UtZeroA st OS s) (F : FreshN st OS N s) : UtZeroA st (OS ∪ N) s :=
  fun u hu p b i hc => h u (F.os hu (nn_ut hc)) p b i hc

theorem CoverR.growN {R : capability.Cap → U64 → Prop} (h : CoverR R st OS s) (F : FreshN st OS N s) :
    CoverR R st (OS ∪ N) s := fun y hy hk hn => by
  obtain ⟨z, hz, hr⟩ := h y (F.os hy hn) hk hn
  exact ⟨z, Or.inl hz, hr⟩

theorem ZombiesFinal.growN (h : ZombiesFinal st OS s) (F : FreshN st OS N s) : ZombiesFinal st (OS ∪ N) s :=
  fun z hz p t n hc y hy hne hk => h z (F.os hz (nn_zb hc)) p t n hc y (F.os hy (nn_key hk)) hne hk

theorem KsOffA.growN (h : KsOffA st Cs OS s) (F : FreshN st OS N s) : KsOffA st Cs (OS ∪ N) s :=
  fun u hu p b i hc => h u (F.os hu (nn_ut hc)) p b i hc

theorem FrameOK.growN (h : FrameOK st H OS s) (F : FreshN st OS N s) : FrameOK st H (OS ∪ N) s :=
  fun y hy ptr size rights x1 x2 x3 x4 hc => h y (F.os hy (nn_fr hc)) ptr size rights x1 x2 x3 x4 hc

theorem CapInv.growN {P : capability.Cap → Prop} (h : CapInv st P OS s) (hP : P .Null) (F : FreshN st OS N s) :
    CapInv st P (OS ∪ N) s := fun y hy => by
  rcases hy with hy | hy
  · exact h y hy
  · rw [F.null y hy]; exact hP

theorem LiveNamed.growN {ia ie : Nat} (h : LiveNamed st H Cs OS ia ie s) : LiveNamed st H Cs (OS ∪ N) ia ie s :=
  fun q k hq hl hia => by
    obtain ⟨x, hx, hn⟩ := h q k hq hl hia
    exact ⟨x, Or.inl hx, hn⟩

theorem A64Layout.growN {ia ie : Nat} (h : A64Layout st H OS ia ie s) (F : FreshN st OS N s) :
    A64Layout st H (OS ∪ N) ia ie s where
  h0 := h.h0
  ksw := h.ksw
  idleIn := h.idleIn
  idleScIn := h.idleScIn
  idleOff u hu p b i hc := h.idleOff u (F.os hu (nn_ut hc)) p b i hc
  ut0 u hu p b i hc := h.ut0 u (F.os hu (nn_ut hc)) p b i hc
  kslo o ho y hy := by
    rcases hy with hy | hy
    · exact h.kslo o ho y hy
    · exact F.ks o ho y hy

theorem BufHold.growN (h : BufHold st H OS s) (F : FreshN st OS N s) : BufHold st H (OS ∪ N) s := fun x hx hb => by
  rcases hx with hx | hx
  · exact h x hx hb
  · rw [F.null x hx]; exact Or.inl rfl

theorem EptSlot.growN (h : EptSlot st H OS s) (F : FreshN st OS N s) : EptSlot st H (OS ∪ N) s := fun x hx hb => by
  rcases hx with hx | hx
  · exact h x hx hb
  · rw [F.null x hx]; exact EptCap.null

theorem FrOff.growN (h : FrOff st Cs OS (L.ksb s) s) (F : FreshN st OS N s) : FrOff st Cs (OS ∪ N) (L.ksb s) s :=
  fun y hy => by
    rcases hy with hy | hy
    · intro ptr size rights x1 x2 x3 x4 hc bits hb
      obtain ⟨h1, h2⟩ := h y hy ptr size rights x1 x2 x3 x4 hc bits hb
      refine ⟨fun z hz => ?_, h2⟩
      rcases hz with hz | hz
      · exact h1 z hz
      · exact F.fo y hy ptr size rights x1 x2 x3 x4 hc bits hb z hz
    · rw [F.null y hy]; exact FrOffP.null _ _ _

/-! ## The generic growth -/

/-- **`SysL` over `OS ∪ N` for fresh zeroed slots `N`** (module docstring; Architect ruling R2). -/
theorem SysL.growN {ia ie : Nat} (B : SysL st H Cs OS ia ie s) (F : FreshN st OS N s) :
    SysL st H Cs (OS ∪ N) ia ie s := by
  obtain ⟨⟨⟨⟨hm, hr, hv, hz, hc⟩, hzf, hk⟩, hfr, hcz, hur⟩, ln, vr, ly, cn, bh, ci, sc, ct, fo, ep, ipc⟩ := B
  exact ⟨⟨⟨⟨hm.growN F, hr.growN F, hv.growN F, hz.growN F, CoverR.growN (R := CovBy) hc F⟩, hzf.growN F, hk.growN F⟩,
    hfr.growN F, CoverR.growN (R := CovZ) hcz F, CapInv.growN hur (UtCP.null H) F⟩, ln.growN, vr, ly.growN F,
    CapInv.growN cn (CnOP.of_not (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)) F, bh.growN F,
    CapInv.growN ci (IdP.null _ _) F, CapInv.growN sc (fun _ _ h => by cases h) F, CapInv.growN ct (CtOffP.null _) F,
    fo.growN F, ep.growN F, ipc⟩

end gen

/-! ## The new TCBs' and CNodes' slots at a creation's end -/

/-- **The slots of the new TCBs (seven each) and of the new CNodes (`2^radix` each)** of a RAM creation (module
docstring). -/
def NewSl (dev : Bool) (nt us aligned win : U64) : Set U64 :=
  {y | dev = false ∧ ∃ j, j < win.val ∧ ∃ i : Nat, ((nt.val = 1 ∧ i < 7) ∨ (nt.val = 4 ∧ i < 2 ^ us.val)) ∧
    y.val = (bjA aligned (zA nt.val us) j).val + 32 * i}

section ends
variable {s0 s1 s' : S} {slot p sb aligned nt us dest off win : U64} {dev : Bool} {H1 H' : Heap} {OS1 : Set U64}
  {lo hi : Nat}

set_option maxHeartbeats 2000000 in
/-- **The new slots are fresh at a creation's end** (module docstring). -/
theorem UtEnd.freshN (U : UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win)
    (X : UtX H H1 lo hi us) (hksw : (L.ksb s').val + 788736 ≤ 2 ^ 64) :
    FreshN st OS1 (NewSl dev nt us aligned win) s' := by
  have hpf := U.A.pf
  have haw := U.A.aw
  have hal := U.A.al
  have hfit : aligned.val + win.val * 2 ^ (zA nt.val us).val ≤ 2 ^ 64 := by omega
  have hks : L.ksb s' = L.ksb s0 := U.E.fr.1.trans U.w1.1
  -- a new slot: its object, its place in the window and its words
  have place : ∀ y ∈ NewSl dev nt us aligned win, dev = false ∧ ∃ j, j < win.val ∧
      (bjA aligned (zA nt.val us) j).val ≤ y.val ∧ y.val + 32 ≤ (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ∧
      (bjA aligned (zA nt.val us) j).val + 2 ^ (zA nt.val us).val ≤ aligned.val + win.val * 2 ^ (zA nt.val us).val ∧
      aligned.val ≤ (bjA aligned (zA nt.val us) j).val := by
    rintro y ⟨hd, j, hj, i, hi, hy⟩
    obtain ⟨hv, hle⟩ := bj_facts hj hfit
    refine ⟨hd, j, hj, by omega, ?_, hle, by rw [hv]; omega⟩
    rcases hi with ⟨h1, hi⟩ | ⟨h4, hi⟩
    · have hz : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
      rw [hz, show (2 : Nat) ^ 12 = 4096 by norm_num]; omega
    · have hz : (zA nt.val us).val = us.val + 5 := by
        rw [h4]; simp [zA, core.num.U64.wrapping_add_val_eq, U64.size_def, U64.numBits]; have := X.us64; omega
      have hP : 2 ^ (us.val + 5) = 2 ^ us.val * 32 := by rw [pow_add]; norm_num
      rw [hz, hP]
      have : (i + 1) * 32 ≤ 2 ^ us.val * 32 := Nat.mul_le_mul_right _ hi
      omega
  have hy8 : ∀ y ∈ NewSl dev nt us aligned win, y.val % 8 = 0 := by
    rintro y ⟨hd, j, hj, i, hi, hyv⟩
    obtain ⟨hv, -⟩ := bj_facts hj hfit
    have hz4 := U.A.z4
    have h8 : 2 ^ 3 ∣ 2 ^ (zA nt.val us).val := Nat.pow_dvd_pow 2 (by omega)
    have : (j * 2 ^ (zA nt.val us).val) % 8 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left h8 j)
    omega
  -- the words of a new slot read zero
  have zero : ∀ y ∈ NewSl dev nt us aligned win, ∀ K : Nat, K < 32 → K % 8 = 0 →
      L.mem s' (wa y ⟨BitVec.ofNat 64 K⟩) = 0#u64 := by
    intro y hy K hK hK8
    obtain ⟨hd, j, hj, i, hi, hyv⟩ := hy
    obtain ⟨hv, hle⟩ := bj_facts hj hfit
    have hyK : (wa y ⟨BitVec.ofNat 64 K⟩).val = y.val + K := by
      obtain ⟨-, j', hj', -, h2, h3, -⟩ := place y ⟨hd, j, hj, i, hi, hyv⟩
      rw [wa_val]; show (y.val + (BitVec.ofNat 64 K).toNat) % 2 ^ 64 = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : K < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    rcases hi with ⟨h1, hi⟩ | ⟨h4, hi⟩
    · -- a TCB slot: `DbgX`'s words below 224
      have hz : (zA nt.val us).val = 12 := by rw [h1]; exact zA_1 us
      have hc := (U.X.2.2 j hj h1).2.2.2.2.2 ⟨BitVec.ofNat 64 (32 * i + K)⟩ (by
        show (BitVec.ofNat 64 (32 * i + K)).toNat < 224
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * i + K < 2 ^ 64)]; omega) (by
        show (BitVec.ofNat 64 (32 * i + K)).toNat % 8 = 0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * i + K < 2 ^ 64)]; omega)
      have e : wa (bjA aligned (zA nt.val us) j) ⟨BitVec.ofNat 64 (32 * i + K)⟩ = wa y ⟨BitVec.ofNat 64 K⟩ := by
        apply UScalar.eq_of_val_eq
        rw [hyK, wa_val]
        show ((bjA aligned (zA nt.val us) j).val + (BitVec.ofNat 64 (32 * i + K)).toNat) % 2 ^ 64 = y.val + K
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * i + K < 2 ^ 64)]
        have h4096 : 2 ^ (zA nt.val us).val = 4096 := by rw [hz]; norm_num
        rw [Nat.mod_eq_of_lt (by omega : (bjA aligned (zA nt.val us) j).val + (32 * i + K) < 2 ^ 64)]
        omega
      rw [← e]; exact hc
    · -- a CNode slot: the zero window
      have hnw : ¬ WKA nt := by unfold WKA; omega
      obtain ⟨-, j', hj', g1, g2, g3, g4⟩ := place y ⟨hd, j, hj, i, Or.inr ⟨h4, hi⟩, hyv⟩
      have h8 := hy8 y ⟨hd, j, hj, i, Or.inr ⟨h4, hi⟩, hyv⟩
      exact U.E.zero hd hnw _ (by show _ % 8 = 0; rw [hyK]; omega) (by rw [hyK]; omega)
        (by rw [hyK]; omega)
  have w0 : ∀ y, wa y ⟨BitVec.ofNat 64 0⟩ = y := fun y => by
    apply UScalar.eq_of_val_eq; rw [wa_val]; show (y.val + (BitVec.ofNat 64 0).toNat) % 2 ^ 64 = _; simp
  refine ⟨fun y hy => ?_, fun y hy => ⟨zero y hy 16 (by omega) (by omega), nxA_zero s' y (zero y hy 24 (by omega) (by omega))⟩,
    fun o ho y hy => ?_, fun x hx ptr size rights x1 x2 x3 x4 hc bits hb y hy => ?_⟩
  · have e0 : L.mem s' y = 0#u64 := by have := zero y hy 0 (by omega) (by omega); rwa [w0] at this
    have := capA_eq (st := st) s' y
    rw [DPF.slot_cap_dec, e0, decode_zero] at this; exact (okinj this).symm
  · obtain ⟨hd, j, hj, g1, g2, g3, g4⟩ := place y hy
    obtain ⟨-, hK⟩ := U.reg
    obtain ⟨wl, wh⟩ := U.whR hd
    rw [hks] at hksw ⊢
    have hov : (wa (L.ksb s0) o).val = (L.ksb s0).val + o.val := by rw [wa_val]; exact Nat.mod_eq_of_lt (by omega)
    rw [hov]
    rcases hK with h | h <;> omega
  · obtain ⟨hd, j, hj, g1, g2, g3, g4⟩ := place y hy
    obtain ⟨wl, wh⟩ := U.whR hd
    have hw0 : 0 < win.val := by omega
    have hfr := U.fr1 hw0
    by_cases hxs : x = slot
    · subst hxs; obtain ⟨nfi, hcs⟩ := U.E.src; rw [hcs] at hc; cases hc
    by_cases hwd : ∃ j', j' < win.val ∧ x = djA dest off j'
    · obtain ⟨j', hj', rfl⟩ := hwd
      rw [U.E.new j' hj'] at hc
      obtain ⟨-, -, -, i, hi, -⟩ := hy
      rcases hi with ⟨h1, -⟩ | ⟨h4, -⟩
      · rw [h1] at hc; simp [newCapA] at hc
      · rw [h4] at hc; simp [newCapA] at hc
    have hk := U.E.keep x hx hxs (fun j' hj' e => hwd ⟨j', hj', e⟩)
    rw [hk] at hc
    obtain ⟨q, z, hq, hbz, hq1, hq2⟩ := (hfr x hx ptr size rights x1 x2 x3 x4 hc bits hb).obj
    have := U.hole q _ hq
    simp only [HKind.bits] at this
    rcases this with h | h <;> omega

end ends

/-! ## The untyped decode with the grown slot set -/

section top
variable {A : Type _} {ar : machine.Arch A}

/-- (gen 142) **`sysLN` with MdbLiveU's `UtEndB` at every creation end** (`sysLN`'s body, moved, over `sysLB`); `sysLN`
is its projection. -/
theorem untyped.decode.sysLNBH (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        UtEndB st Cs H1 s1 s' dev aligned nt us win → WinHi st s' aligned nt us win.val → I H' (OS1 ∪ NewSl dev nt us aligned win) s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ := by
  refine WP.spec_mono (untyped.decode.sysLBH hA D P B hcap hfm a lbl len buf
    (fun H' O s' => ∃ Nw : Set U64, ((L.ksb s').val + 788736 ≤ 2 ^ 64 → FreshN st O Nw s') ∧ I H' (O ∪ Nw) s')
    ⟨∅, fun _ => FreshN.empty OS s0, by rw [Set.union_empty]; exact hI0⟩
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp UB WH =>
      ⟨NewSl dev nt us aligned win, fun hk => E.freshN X hk, hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp UB WH⟩)
    ?_
  rintro ⟨r, s', a'⟩ ⟨H', O, B', Nw, hF, hI'⟩
  exact ⟨H', O ∪ Nw, B'.growN (hF B'.ly.ksw), hI'⟩

/-- Project the original post from the shared creation proof. -/
theorem untyped.decode.sysLNB (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        UtEndB st Cs H1 s1 s' dev aligned nt us win → I H' (OS1 ∪ NewSl dev nt us aligned win) s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ :=
  untyped.decode.sysLNBH hA D P B hcap hfm a lbl len buf I hI0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp UB _ =>
      hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp UB

/-- **`sysLZ` with the slot set grown by the new TCBs' and CNodes' slots** (module docstring): `I` at
`OS1 ∪ NewSl …` at every creation's end, `SysL` there by `SysL.growN` / `UtEnd.freshN`. -/
theorem untyped.decode.sysLN (hA : P0.ArchTotal ar) {U Ac : Set U64} {s0 : S}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot p sb fi : U64} {dev : Bool} {ia ie : Nat}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s0 (.Untyped p sb fi dev) extra)
    (P : SysPlace st H Cs H.frame Rp Nt OS s0 extra slot) (B : SysL st H Cs OS ia ie s0)
    (hcap : obj.Slot.cap st slot s0 = ok (.Untyped p sb fi dev)) (hfm : A64FrameMasks st s0) (a : A)
    (lbl len buf : U64) (I : Heap → Set U64 → S → Prop) (hI0 : I H OS s0)
    (hI : ∀ (H1 H' : Heap) (OS1 : Set U64) (s1 s' : S) (lo hi : Nat) (aligned nt us dest off win : U64),
      UtEnd st H Cs OS s0 slot p sb dev H1 H' OS1 s1 s' lo hi aligned nt us dest off win → UtX H H1 lo hi us →
        (win.val = 0 ∨ ∃ reset, UtArgs st s0 extra slot p sb fi dev reset aligned nt us dest off win) →
        (H1 = H ∨ (dev = false ∧ (∃ v, cdt.ensure_no_children st s0 slot = ok (.Ok v)) ∧ lo = p.val ∧
          hi = p.val + 2 ^ sb.val)) →
        I H' (OS1 ∪ NewSl dev nt us aligned win) s') :
    untyped.decode st ar s0 a lbl len slot (.Untyped p sb fi dev) buf extra ⦃ r s' _ =>
      ∃ (H' : Heap) (OS' : Set U64), SysL st H' Cs OS' ia ie s' ∧ I H' OS' s' ⦄ :=
  untyped.decode.sysLNB hA D P B hcap hfm a lbl len buf I hI0
    fun H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp _ => hI H1 H' OS1 s1 s' lo hi aligned nt us dest off win E X hw hp

end top

end ST
end R
end W7

end

end Fl4ProofsA64.P1
