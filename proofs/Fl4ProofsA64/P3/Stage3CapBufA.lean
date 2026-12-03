/-
P3 (AArch64, merge line, D8 step 5 `of_capFrame`, part (i)): **the IPC-buffer fields across an in-place cap write**.

`msg.lookup_ipc_buffer` reads only the pointer, size, rights and device flag of a `Frame` cap in the buffer slot (not
`mapped` / `ept` / `asid` / `va`), so `lookup_ipc_buffer_mapA`: the lookup is unchanged by a `MapAlikeA` update of the
slot. Hence **`BufNativeA.mapA`** (the new frame stays native: the arm's `ept' = false` fact) and **`BufCover.mapA`**
(with the old `BufNativeA`, which rules out a Stage-2 buffer cap whose spec cap `ipcBufOfA` ignores).
No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3CapFrameA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- **The IPC-buffer lookup across an in-place update of the buffer slot** (module docstring). -/
theorem lookup_ipc_buffer_mapA {s r : S} {t : U64} (b : Bool) (ib : L.mem r (ibWordA t) = L.mem s (ibWordA t))
    (k : MapAlikeA (capA st r (sbWordA t)) (capA st s (sbWordA t))) :
    msg.lookup_ipc_buffer st r b t = msg.lookup_ipc_buffer st s b t := by
  unfold msg.lookup_ipc_buffer
  rw [ipc_buffer_word, ipc_buffer_word, ib]
  have hsl : obj.Tcb.slot t layout.tcb.SLOT_BUFFER = ok (sbWordA t) := by simp [obj.Tcb.slot, lift, sbWordA]
  rw [hsl]
  simp only [bind_ok]
  rw [capA_eq (st := st) r (sbWordA t), capA_eq (st := st) s (sbWordA t)]
  simp only [bind_ok]
  generalize capA st r (sbWordA t) = d at k ⊢
  generalize capA st s (sbWordA t) = c at k ⊢
  cases k <;> rfl

/-- `BufNativeA` across an in-place update of the buffer slots, the new buffer frame being native. -/
theorem BufNativeA.mapA {T : Set U64} {s r : S} (h : BufNativeA T (L.mem s))
    (hn : ∀ t ∈ T, ∀ p sz rr dv m e a v, capA st r (sbWordA t) = .Frame p sz rr dv m e a v → e = false) :
    BufNativeA T (L.mem r) := by
  intro t ht
  rw [bufSlot_eqA, capAtA_eq (st := st)]
  generalize hc : capA st r (sbWordA t) = cc
  cases cc with
  | Frame p sz rr dv m e a v => exact hn t ht p sz rr dv m e a v hc
  | _ => trivial

/-- A frame cap's `CapEqA` is its `absCapA`. -/
theorem capEq_of_frameA {c : capability.Cap} {a : Fl4SpecA64.Cap} (h : CapEqA c a)
    (hf : ∃ p R vms md, absCapA c = .archObjectCap (.frameCap p R vms false md)) : a = absCapA c := by
  obtain ⟨p, R, vms, md, hf⟩ := hf
  cases c <;> first | exact h.symm | (simp [absCapA] at hf; done)

/-- **The IPC buffer a TCB's frame cap names, across an in-place update of that cap.** -/
theorem ipcBuf_mapA {x x' : Fl4SpecA64.Tcb} {d c1 : capability.Cap} (km : MapAlikeA d c1)
    (hn : ∀ p sz rr dv m e a v, c1 = .Frame p sz rr dv m e a v → e = false) (c : CapEqA c1 x.tcbIpcframe)
    (abs' : absCapA d = x'.tcbIpcframe)
    (hf : ∃ p R vms md, x'.tcbIpcframe = .archObjectCap (.frameCap p R vms false md))
    (hbuf : x'.tcbIpcBuffer = x.tcbIpcBuffer) (b : Bool) : ipcBufOfA b x' = ipcBufOfA b x := by
  have hf2 : ∃ p R vms md, absCapA d = .archObjectCap (.frameCap p R vms false md) := by rw [abs']; exact hf
  have hx : x.tcbIpcframe = absCapA c1 := by
    have key : ∃ p R vms md, absCapA c1 = .archObjectCap (.frameCap p R vms false md) := by
      cases km with
      | refl => exact hf2
      | frame p sz rr dv m e a v m' e' a' v' =>
        have hn' := hn p sz rr dv m e a v rfl
        subst hn'
        cases e' <;> simp [absCapA, absFrameE] at hf2 ⊢
        subst hf2
        simp
      | _ => simp [absCapA] at hf2
    exact capEq_of_frameA c key
  unfold ipcBufOfA
  rw [hx, ← abs', hbuf]
  rw [← abs'] at hf
  cases km with
  | refl => rfl
  | frame p sz rr dv m e a v m' e' a' v' =>
    have hn' := hn p sz rr dv m e a v rfl
    subst hn'
    cases e' <;> cases dv <;> simp [absCapA, absFrameE] at hf ⊢
  | _ => simp [absCapA] at hf

/-- **`BufCover` across an in-place update of the buffer slots** (module docstring). -/
theorem BufCover.mapA {th : TypedHeapA} {T : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {s r : S}
    {σ σ' : Fl4SpecA64.State Unit} (h : BufCover st T Bf s σ) (hN : BufNativeA T (L.mem s))
    (R : StateRelA th (L.mem s) σ) (R' : StateRelA th (L.mem r) σ') (hT : ∀ t ∈ T, th t = some .tcb)
    (HS : SpecSlotA σ σ') (ib : ∀ t ∈ T, L.mem r (ibWordA t) = L.mem s (ibWordA t))
    (k : ∀ t ∈ T, MapAlikeA (capA st r (sbWordA t)) (capA st s (sbWordA t))) : BufCover st T Bf r σ' := by
  intro t ht x' b sb w hx' hb hl
  obtain ⟨x, hx, hs⟩ := R.tcb t (hT t ht)
  obtain ⟨y', hy', hs'⟩ := R'.tcb t (hT t ht)
  rw [hx'] at hy'; cases hy'
  obtain ⟨y, hy, ey⟩ := HS.tcb hx
  rw [hx'] at hy; cases hy
  have hbuf : x'.tcbIpcBuffer = x.tcbIpcBuffer := by
    have h0 := congrArg Fl4SpecA64.Tcb.tcbIpcBuffer ey; exact h0
  have slot : ∀ {m : U64 → U64} {z : Fl4SpecA64.Tcb} {a : U64},
      SlotRelA m a (tcbCnodeMap z (tcbCnodeIndex 2)) → CapEqA (capAtA m a) z.tcbIpcframe := by
    rintro m z a ⟨ac, e, hc⟩
    rw [tcbCnodeMap_twoA] at e
    cases e
    exact hc.2
  have c := slot (hs 2 (by decide))
  have c' := slot (hs' 2 (by decide))
  rw [bufSlot_eqA, capAtA_eq (st := st)] at c c'
  have hfr : ∃ p R vms md, x'.tcbIpcframe = .archObjectCap (.frameCap p R vms false md) := by
    unfold ipcBufOfA at hb
    split at hb
    · next e => exact ⟨_, _, _, _, e⟩
    · cases hb
  have abs' : absCapA (capA st r (sbWordA t)) = x'.tcbIpcframe := by
    obtain ⟨fp, fR, fv, fm, hfr'⟩ := hfr
    rcases c'.eq_or_pt with e | ⟨_, _, _, e⟩
    · exact e.symm
    · rw [hfr'] at e; cases e
  have hn := hN t ht
  rw [bufSlot_eqA, capAtA_eq (st := st)] at hn
  have hb0 : ipcBufOfA b x = some sb := by
    rw [← ipcBuf_mapA (k t ht) (fun p sz rr dv m e a v h => by rw [h] at hn; exact hn) c abs' hfr hbuf b]
    exact hb
  have hlk : msg.lookup_ipc_buffer st r b t = msg.lookup_ipc_buffer st s b t :=
    lookup_ipc_buffer_mapA b (ib t ht) (k t ht)
  rw [hlk] at hl
  exact h t ht x b sb w hx hb0 hl

end

end

end Fl4ProofsA64.P3
