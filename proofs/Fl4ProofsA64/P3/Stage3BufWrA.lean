/-
P3 (aarch64, A64-P3 Stage-3 D8/T1, contract §13.4 step 1): **`JStage3A` across a step that also writes IPC buffer
words and user memory** (frame class F0u).

* The tracked buffer words are off the `OS` slots, the VSpace relation's words, the table pages and the VCPU words
  (the record's `bufOff`, `P3/Stage3FieldsA`). Their typed slots, TCB links and kernel-state words are derived here
  from `IpcSchedPlacementA.buffer` and `PlaceA`.
* **`JStage3A.specZero_of_bufA`** (D12): user memory changed only inside typed `other` objects (the buffer frames)
  is kept on the free untyped (J10), by `ObjAllocA`.
* **`JStage3A.of_schedWrU`**: `of_schedWrN` with `BufW Bf` added to the write set and user memory changed inside
  those objects only.
-/
import Fl4ProofsA64.P3.Stage3SchedWrNA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 J7 : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- A buffer word is not a word of a typed slot. -/
theorem JStage3A.buf_slot_offA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {y b : U64}
    (hy : IsSlotA Z.th y) (y1 : y.val ≤ b.val) (y2 : b.val < y.val + 32) : ¬ BufW Bf b := by
  intro hw
  have P := J.sr.place
  obtain ⟨e, len, he, e1, e2⟩ := J.ipcPlace.buffer b hw
  obtain ⟨p, k, hk, p1, p2, hkind⟩ : ∃ p k, Z.th p = some k ∧ p.val ≤ y.val ∧ y.val + 32 ≤ p.val + k.size ∧
      k ≠ .other len := by
    obtain ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩ := hy
    · obtain ⟨k, hk, hs, hv⟩ := slotVA_of P hr (j := i) (by rw [cnode_size]; omega)
      exact ⟨p, k, hk, by omega, by omega, fun e' => by rw [e', hr] at hk; cases hk⟩
    · obtain ⟨k, hk, hs, hv⟩ := tcb_slotV P ht hi
      have : i < 7 := hi
      exact ⟨p, k, hk, by omega, by omega, fun e' => by rw [e', ht] at hk; cases hk⟩
  have hne : p ≠ e := fun h => hkind (by subst h; exact Option.some.inj (hk.symm.trans he))
  have := P.apart p e k (.other len) hk he hne
  have hsz : ObjKindA.size (.other len) = len := rfl
  omega

/-- A buffer word is no VCPU-link word of a TCB. -/
theorem JStage3A.buf_link_offA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {t K : U64} (ht : t ∈ Z.T)
    (hK : K = 3664#u64 ∨ K = 3672#u64) : ¬ BufW Bf (wa t K) := by
  intro hw
  have P := J.sr.place
  obtain ⟨e, len, he, e1, e2⟩ := J.ipcPlace.buffer _ hw
  have hth : Z.th t = some .tcb := (J.sr.thT t).2 ht
  have hfit := (J.sr.core.tcbs t ht).fits
  have hKv : K.val = 3664 ∨ K.val = 3672 := by rcases hK with rfl | rfl <;> simp
  have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
  have hne : t ≠ e := fun h => by
    subst h
    rw [hth] at he
    cases he
  have := P.apart t e .tcb (.other len) hth he hne
  have hsz : ObjKindA.size (.other len) = len := rfl
  have hsz' : ObjKindA.size .tcb = 4096 := rfl
  omega

/-- A buffer word is off the kernel-state block. -/
theorem JStage3A.buf_ksA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {b : U64} (h : BufW Bf b) :
    b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
  obtain ⟨e, len, he, e1, e2⟩ := J.ipcPlace.buffer b h
  have P := J.sr.place
  have := P.ks e (.other len) he (fun hn => by have := P.irqK he hn; cases this)
  have hsz : ObjKindA.size (.other len) = len := rfl
  omega

/-- The buffer words are extra words off the footprint. -/
theorem JStage3A.bufXOffA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    : XOffA (st := st) Z H OS s (BufW Bf) where
  os := J.bufOff.os
  slot := fun _ _ hy h1 h2 => J.buf_slot_offA hy h1 h2
  link := fun _ ht _ hK => J.buf_link_offA ht hK
  irq := fun i hi h => by
    have hv := irqWordA_val J.sr.ksFit hi
    have hksz : ksSizeA = 788736 := rfl
    have := J.buf_ksA h
    omega
  vs := fun b h hw => J.bufOff.vs b hw h
  page := fun p hp o o1 o2 hw => J.bufOff.page _ hw p hp o o1 o2 rfl
  vcw := fun v hv o ho hw => J.bufOff.vcw _ hw v hv o (by rcases ho with h | h <;> omega) (by rcases ho with h | h <;> omega) rfl
  dom := fun b hd hw => by
    have hksz : ksSizeA = 788736 := rfl
    have := J.buf_ksA hw
    unfold DomW at hd
    omega
  ipi := fun o ho hw => by
    have hksz : ksSizeA = 788736 := rfl
    obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
    have := J.buf_ksA hw
    omega

/-- **(D12) J10 across a step changing user memory only inside typed `other` objects**: such an object is off every
free untyped part (`ObjAllocA`). -/
theorem JStage3A.specZero_of_bufA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m) {σ' : Fl4SpecA64.State Unit}
    (hum : ∀ x, σ'.machineState.underlyingMemory x ≠ σ.machineState.underlyingMemory x →
      ∃ p len, Z.th p = some (.other len) ∧ p.val ≤ (fl4Ptr x).val ∧ (fl4Ptr x).val < p.val + len) :
    ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x := by
  intro x hf
  by_contra hne
  obtain ⟨p, len, hp, h1, h2⟩ := hum x hne
  obtain ⟨u, hu, q, b, fi, d, hc, -, f1, f2⟩ := hf
  have hsz : ObjKindA.size (.other len) = len := rfl
  have hO := J.objAlloc p len (Or.inr (Or.inr (Or.inl ⟨.other len, hp, hsz.symm⟩))) u hu q b fi d hc
  omega

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across a scheduler or IPC step that writes buffer words and user memory** (module docstring). -/
theorem JStage3A.of_schedWrU {Rj : Set U64 → JSlotA S} {s' : S} {a' : A} {σ' : Fl4SpecA64.State Unit}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ BufW Bf b))
    (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hum : ∀ x, σ'.machineState.underlyingMemory x ≠ σ.machineState.underlyingMemory x →
      ∃ p len, Z.th p = some (.other len) ∧ p.val ≤ (fl4Ptr x).val ∧ (fl4Ptr x).val < p.val + len)
    (har : AR a' Z.hw) (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (hXvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → ¬ BufW Bf b) (bufAl : UtBufAlA Z.T σ')
    (hXvc : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 →
      ¬ BufW Bf (core.num.U64.wrapping_add v o))
    (sys : SysInvA st H Z.Cs OS U Ac Pp Tb Lv ia ie s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack)
    (bufCover : BufCover st Z.T Bf s' σ')
    (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (symL : SymL st H Z.Cs s')
    (schedValid : SchedValidA σ')
    (j5 : J5 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (j7 : J7A st Rj { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac Pp Tb Lv ia ie N E Rp
      Bf stack κ n J5 (J7A st Rj) s' a' σ' m :=
  JStage3A.of_schedWrX (symL := symL) (schedValid := schedValid) (vcX := hXvc) J J.bufXOffA hXvs bufAl w HS SSz Qk (J.specZero_of_bufA hum) har hcurOf sys sq poolOff sr scCov ep ntfn
    reply bufCover idleNoFault mcp yieldRel sinv sidle runVcpu blkQ j5 j7

end

end

end Fl4ProofsA64.P3
