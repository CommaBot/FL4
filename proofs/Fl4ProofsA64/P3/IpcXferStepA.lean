/-
P3 (aarch64, Stage-3 `IpcExtraCapTransferA`): **the pieces of one iteration of FL4's `transfer_caps` loop**.

* `UnwCA ep c` (FL4 unwraps `c`: an endpoint cap to `ep`), `unwrapped_badgeA`, `UnwCA.of_shapeA`,
  `UnwCA.of_fullA`, `UnwCA.capRelA` (the related spec cap and its badge); `sunw_nullA`.
* `ExtraCapsRelA`: FL4's extra-cap array against the spec's looked-up caps (the non-null prefix are the caps'
  slots, related, read by `getCap`; the entry after it is null).
* `index_castA` (the array read at a `U64` index), `shl_bvA` (`1 <<< j` as the spec's; CnodeDelHookA's
  `shl_radixA` argument), `FootA.of_ksbA`.
* `unwrap_stepA`: the badge store into the receive buffer against l4v `set_extra_badge`, with `JAtZAX`, the MDB
  tree, `SInvXA` and the buffer's user frames carried (the store's word is off the footprint and no cap word).

Case hypotheses only; no named premise. New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.IpcXferDeriveA
import Fl4ProofsA64.P3.InsBaseA
import Fl4ProofsA64.P3.UnmapS1JA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3.Endp
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-- FL4 unwraps `c` at `ep` (module docstring). -/
def UnwCA (ep : U64) (c : capability.Cap) : Prop := ∃ b x y z w, c = .Endpoint ep b x y z w

theorem unwrapped_badgeA (c : capability.Cap) (ep : U64) :
    (¬ UnwCA ep c ∧ ipc.unwrapped_badge c ep = ok none) ∨
    ∃ b x y z w, c = .Endpoint ep b x y z w ∧ ipc.unwrapped_badge c ep = ok (some b) := by
  cases c with
  | Endpoint p b x y z w =>
    by_cases h : p = ep
    · subst h
      exact Or.inr ⟨b, x, y, z, w, rfl, by simp [ipc.unwrapped_badge]⟩
    · refine Or.inl ⟨fun ⟨_, _, _, _, _, e⟩ => ?_, by simp [ipc.unwrapped_badge, h]⟩
      injection e with e1
      exact h e1
  | _ => exact Or.inl ⟨(fun ⟨_, _, _, _, _, e⟩ => by cases e), rfl⟩

theorem UnwCA.of_shapeA {ep : U64} {d c : capability.Cap} (h : shapeA d = shapeA c) (hd : UnwCA ep d) :
    UnwCA ep c := by
  obtain ⟨b, x, y, z, w, rfl⟩ := hd
  cases c <;> simp [shapeA] at h
  case Endpoint p b' x' y' z' w' => exact ⟨b', x', y', z', w', by rw [h]⟩

theorem UnwCA.of_fullA {ep : U64} {d c : capability.Cap} (h : FullA d c) (hd : UnwCA ep d) : UnwCA ep c := by
  rcases h with rfl | ⟨p, b, i, e, i1, -, rfl, -⟩
  · exact hd
  · obtain ⟨_, _, _, _, _, e⟩ := hd
    cases e

/-- The spec cap related to an unwrapped cap is the endpoint cap with its badge. -/
theorem UnwCA.capRelA {ep : U64} {c : capability.Cap} {a : Cap} (hc : CapRelA c a) (h : UnwCA ep c) :
    ∃ b x y z w, c = .Endpoint ep b x y z w ∧ a = absCapA c ∧ capEpBadge a = b.bv := by
  obtain ⟨b, x, y, z, w, rfl⟩ := h
  have ha : absCapA (.Endpoint ep b x y z w) = a := hc.2
  exact ⟨b, x, y, z, w, rfl, ha.symm, by rw [← ha]; rfl⟩

theorem sunw_nullA (ep : Option ObjRef) : ¬ SUnwA ep .nullCap := fun h => by
  have := h.1
  simp [isEpCap] at this

/-- FL4's extra-cap array against the spec's looked-up caps (module docstring). -/
def ExtraCapsRelA (th : TypedHeapA) (mem : U64 → U64) (σ : State Unit)
    (extra : Aeneas.Std.Array obj.Slot 3#usize) (caps : List (Cap × CslotPtr)) : Prop :=
  caps.length ≤ 3 ∧ (caps.length < 3 → extra.val[caps.length]? = some 0#u64) ∧
  ∀ j (hj : j < caps.length), extra.val[j]? = some (cslotAddrA (caps[j]).2) ∧ AbsSlotA th (caps[j]).2 ∧
    CapRelA (capAtA mem (cslotAddrA (caps[j]).2)) (caps[j]).1 ∧
    getCap (Z := Unit) (caps[j]).2 σ = ({((caps[j]).1, σ)}, False)

theorem index_castA (extra : Aeneas.Std.Array obj.Slot 3#usize) {j : U64} (hj : j.val < 3) :
    ∃ x, Aeneas.Std.Array.index_usize extra (UScalar.cast .Usize j) = ok x ∧ extra.val[j.val]? = some x := by
  have hc : (UScalar.cast .Usize j).val = j.val := by
    have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> simp [e]
    rw [UScalar.cast_val_eq]; simp only [UScalar.size, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hl : (UScalar.cast .Usize j).val < extra.val.length := by
    rw [extra.property, hc]; simpa using hj
  obtain ⟨x, hx, e⟩ := spec_existsA (Aeneas.Std.Array.index_usize_spec extra _ hl)
  refine ⟨x, hx, ?_⟩
  rw [e, ← hc]
  simp [hl]

theorem shl_bvA {j : U64} (hj : j.val < 64) :
    ∃ v : U64, (1#u64 <<< (j &&& 63#u64)) = ok v ∧ v.bv = (1 : BitVec 64) <<< j.val := by
  have h63 : (j &&& 63#u64).val = j.val := by
    have : (j &&& 63#u64).val = j.val % 64 := by simp; exact Nat.and_two_pow_sub_one_eq_mod j.val 6
    rw [this]; exact Nat.mod_eq_of_lt hj
  obtain ⟨z, hz, hv, -⟩ := spec_existsA (U64.ShiftLeft_spec 1#u64 (j &&& 63#u64) (by rw [h63]; omega))
  refine ⟨z, hz, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 ^ j.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
  have h1 : (1#u64 : U64).val = 1 := rfl
  have hz' : z.val = 2 ^ j.val := by
    rw [hv, h63, Nat.shiftLeft_eq, h1, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hlt)
  show z.val = _
  rw [hz', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp
  exact (Nat.mod_eq_of_lt (lt_of_lt_of_eq hlt (by norm_num))).symm

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- A footprint word at a state with the same kernel-state base and core is one at the first. -/
theorem FootNA.withGA {Z : XSetsA} {G : MdbGhostA} {s : S} {b : U64}
    (h : FootNA (L := L) { Z with G := G } s b) : FootNA (L := L) Z s b := by
  cases h with
  | node c _ hc' ho => exact .node c _ hc' ho
  | cur _ ho => exact .cur _ ho
  | cur2 _ ho => exact .cur2 _ ho
  | tcb y _ hy ho => exact .tcb y _ hy ho
  | tcb2 y _ hy ho => exact .tcb2 y _ hy ho
  | sc c hc' => exact .sc c hc'
  | sc2 c hc' => exact .sc2 c hc'
  | irq i hi => exact .irq i hi
  | glob _ ho => exact .glob _ ho
  | vcpu v _ hv hw => exact .vcpu v _ hv hw
  | vs _ hb => exact .vs _ hb
  | ext _ hb => exact .ext _ hb

/-- A footprint word at the ghost `G` and a state with the same kernel-state base and core is one of `Z` at the
first. -/
theorem FootA.of_ksbA {Z : XSetsA} {G : MdbGhostA} {s s1 : S} (hk : L.ksb s1 = L.ksb s)
    (hcp : L.cpu s1 = L.cpu s) {b : U64} (h : FootA (L := L) { Z with G := G } s1 b) : FootA (L := L) Z s b := by
  cases h with
  | slot y _ hy hw => exact .slot y _ hy hw
  | nslot _ hn => exact .nslot _ (FootNA.withGA (FootNA.of_ksbA hk hcp hn))

theorem OSKeep.transA {OS : Set U64} {s1 s2 s3 : S} (h1 : OSKeep st OS s1 s2) (h2 : OSKeep st OS s2 s3) :
    OSKeep st OS s1 s3 := fun y hy => by
  obtain ⟨a1, a2, a3, a4⟩ := h1 y hy
  obtain ⟨b1, b2, b3, b4⟩ := h2 y hy
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4⟩

theorem OSKeep.reflA {OS : Set U64} (s : S) : OSKeep st OS s s := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem SInvXA.setUmA {σ : State Unit} {m : McState} {n : Nat} (um : Word → Word8) (h : SInvXA σ m n) :
    SInvXA (setUm σ um) m n :=
  { mc := h.mc, view := h.view, curTcb := h.curTcb, idleTcb := h.idleTcb, onlyIdle := h.onlyIdle,
    idleSc := h.idleSc, curSc := h.curSc, ctQ := h.ctQ, idleQ := h.idleQ, rq := h.rq, rls := h.rls,
    rpos := h.rpos, zc := h.zc, rlsRun := h.rlsRun, curScReady := h.curScReady, faultSt := h.faultSt,
    irqN := ⟨h.irqN.node, h.irqN.slot, h.irqN.ref⟩ }

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS : Set U64}

/-- **The badge store** (module docstring). -/
theorem unwrap_stepA {s0 s : S} {a : A} {σ0 σ : State Unit} {m : McState} {G : MdbGhostA}
    (B0 : InsBaseA (L := L) AR Z H OS s0 a σ0 m)
    (J : JAtZAX (L := L) AR { Z with G := G } s a σ m) (hT : TreeA st OS G.chains G.par s)
    (hks : L.ksb s = L.ksb s0) (hcp : L.cpu s = L.cpu s0)
    {buf : U64} {rb : ObjRef} {k : U64} (hk : k.val < 128) {n : Nat} (hn : n < 128)
    (hbal : (bufAddr rb n).toNat % 8 = 0) (hbu : inUserFrame (bufAddr rb n) σ)
    (hbF : ¬ FootA (L := L) Z s0 (bufW buf k))
    (hbC : ¬ InOS OS (bufW buf k)) (hbA : Aligned (bufW buf k)) (v : U64) (v' : Word) :
    ∃ σ', storeWordOffs (Z := Unit) rb n v' σ = ({((), σ')}, False) ∧ (∃ um, σ' = setUm σ um) ∧
      JAtZAX (L := L) AR { Z with G := G } (L.wr s (bufW buf k) v) a σ' m ∧
      TreeA st OS G.chains G.par (L.wr s (bufW buf k) v) ∧ OSKeep st OS s (L.wr s (bufW buf k) v) ∧
      L.ksb (L.wr s (bufW buf k) v) = L.ksb s0 ∧ L.cpu (L.wr s (bufW buf k) v) = L.cpu s0 := by
  have hw := writesIn_wr (st := st) (s := s) (v := v) hbA
  have hal : ∀ b, FootA (L := L) { Z with G := G } s b → Aligned b :=
    FootA.aligned J.1 (fun c hc o h1 h2 => by rw [nodeAt_ksb hks]; exact B0.nodes c hc o h1 h2) B0.scAl B0.vcAl
  have J1 : JAtZAX (L := L) AR { Z with G := G } (L.wr s (bufW buf k) v) a σ m := J.of_writesIn hw (fun b hb hf => hbF (hb ▸ FootA.of_ksbA hks hcp hf)) hal
  have hO : OSKeep st OS s (L.wr s (bufW buf k) v) :=
    OSKeep.of_off B0.os hw fun y hy o o1 _ e => by
      have hfit := B0.os.fit y hy
      have hv : (core.num.U64.wrapping_add y o).val = y.val + o.val := by
        rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact hbC (e ▸ ⟨y, hy, by omega, by omega⟩)
  refine ⟨_, storeWordOffs_eq σ rb n v' hbal hbu, ⟨_, rfl⟩, JAtZAX.of_msA J1 ⟨_, rfl⟩, treeA_of_mem hT hO, hO,
    (L.ksb_wr _ _ _).trans hks, (L.cpu_wr _ _ _).trans hcp⟩

end

end
end Fl4ProofsA64.P3.Endp
