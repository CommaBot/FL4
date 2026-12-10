/-
P3 (aarch64, A64-P3 Stage-3 integration; Architect ruling 01:27Z, widening): **`JStage3A` across a scheduler step that also
writes IPC objects** (the timer-fire / IRQ-arm / timeout-send frames).

* **`IpcObjWA N E Rp`**: the words of the notifications, endpoints and replies of the IPC ghost sets (64 / 16 / 32 bytes).
  **`SchedStepNWA`** = `SchedStepWA` ∪ `IpcObjWA`.
* `JStage3A.ipc_*A`: an IPC object word misses the kernel-state block (`PlaceA.ks`), TCB and typed-slot words
  (`PlaceA.apart`), every non-IPC heap object (`HeapOK.disj`, with `UtIpcHeapA`) and `H.omega ∖ H.frame` (the CSpace /
  VSpace / table / VCPU words).
* **`XOffA`** / **`JStage3A.of_schedWrX`** (D8/T1, F0u): the same step with extra written words off the record's
  footprint and user memory kept on the free untyped only; `of_schedWrN` is its instance.
* **`JStage3A.of_schedWrN`**: the sibling of `of_schedWr` (statement unchanged) whose write set is `SchedStepNWA`, the
  spec step `SpecSchedA` (notification / endpoint / reply objects may change, by kind) and the IPC relations supplied by
  the caller as before.

No new premise.
-/
import Fl4ProofsA64.P3.Stage3SchedWrA
import Fl4ProofsA64.P3.Stage3SortInsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-- The words of the IPC objects (notifications 64, endpoints 16, replies 32 bytes). -/
def IpcObjWA (N E Rp : Set U64) (b : U64) : Prop :=
  (∃ n ∈ N, n.val ≤ b.val ∧ b.val < n.val + 64) ∨ (∃ e ∈ E, e.val ≤ b.val ∧ b.val < e.val + 16) ∨
    ∃ r ∈ Rp, r.val ≤ b.val ∧ b.val < r.val + 32

/-- **The write set of a scheduler step that may write IPC objects.** -/
def SchedStepNWA (N E Rp : Set U64) (Z : XSetsA) (m : Fl4SpecA64.McState) (σ : Fl4SpecA64.State Unit) (s : S)
    (b : U64) : Prop :=
  SchedStepWA (st := st) Z m σ s b ∨ IpcObjWA N E Rp b

section off
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {J5 : JSlotA S} {R : Set U64 → JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
  {m : Fl4SpecA64.McState}
  (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st R) s a σ m)
include J

/-- An IPC word lies in an endpoint, notification or reply heap object. -/
theorem JStage3A.ipc_hobjA {b : U64} (h : IpcObjWA N E Rp b) :
    ∃ p k, H p = some k ∧ (k = .ep ∨ k = .ntfn ∨ k = .reply) ∧ InObj p k b := by
  rcases h with ⟨n, hn, h1, h2⟩ | ⟨e, he, h1, h2⟩ | ⟨r, hr, h1, h2⟩
  · exact ⟨n, .ntfn, J.utIpc.ntfn n hn, Or.inr (Or.inl rfl), h1, by simpa [HKind.bits] using h2⟩
  · exact ⟨e, .ep, J.utIpc.ep e he, Or.inl rfl, h1, by simpa [HKind.bits] using h2⟩
  · exact ⟨r, .reply, J.utIpc.reply r hr, Or.inr (Or.inr rfl), h1, by simpa [HKind.bits] using h2⟩

/-- An IPC word lies in a typed-heap `other` object of the IPC placement. -/
theorem JStage3A.ipc_thA {b : U64} (h : IpcObjWA N E Rp b) :
    ∃ p len, Z.th p = some (.other len) ∧ p.val ≤ b.val ∧ b.val < p.val + len := by
  rcases h with ⟨n, hn, h1, h2⟩ | ⟨e, he, h1, h2⟩ | ⟨r, hr, h1, h2⟩
  · exact ⟨n, 64, J.ipcPlace.notification n hn, h1, h2⟩
  · exact ⟨e, 16, J.ipcPlace.endpoint e he, h1, h2⟩
  · exact ⟨r, 32, J.ipcPlace.reply r hr, h1, h2⟩

/-- An IPC word is off the kernel-state block. -/
theorem JStage3A.ipc_ksA {b : U64} (h : IpcObjWA N E Rp b) :
    b.val < (L.ksb s).val ∨ (L.ksb s).val + ksSizeA ≤ b.val := by
  obtain ⟨e, len, he, e1, e2⟩ := J.ipc_thA h
  have P := J.sr.place
  have := P.ks e (.other len) he (fun hn => by have := P.irqK he hn; cases this)
  have hsz : ObjKindA.size (.other len) = len := rfl
  omega

/-- An IPC word is in no heap object of a non-IPC kind. -/
theorem JStage3A.ipc_off_hobjA {v : U64} {kv : HKind} (hv : H v = some kv)
    (hkv : ¬ (kv = .ep ∨ kv = .ntfn ∨ kv = .reply)) {b : U64} (hin : InObj v kv b) :
    ¬ IpcObjWA N E Rp b := by
  intro h
  obtain ⟨p, k, hp, hk, hin2⟩ := J.ipc_hobjA h
  by_cases e : p = v
  · subst e; rw [hv] at hp; cases hp; exact hkv hk
  · have := J.sys.ent.heap.disj p k v kv hp hv e
    unfold InObj at hin hin2
    omega

/-- An IPC word is not in `H.omega ∖ H.frame` (the CSpace, VSpace, table and VCPU words). -/
theorem JStage3A.ipc_omegaA {b : U64} (hΩ : b ∈ H.omega) (hF : b ∉ H.frame) : ¬ IpcObjWA N E Rp b := by
  intro h
  obtain ⟨p, k, hp, hk, hin⟩ := J.ipc_hobjA h
  obtain ⟨hal, q, kq, hq, hkq, hinq⟩ := hΩ
  by_cases e : q = p
  · subst e; rw [hp] at hq; cases hq
    rcases hk with rfl | rfl | rfl
    · rcases hkq with hh | ⟨z, hh⟩ | ⟨z, hh⟩ | ⟨hh, -⟩ <;> cases hh
    · rcases hkq with hh | ⟨z, hh⟩ | ⟨z, hh⟩ | ⟨-, hw⟩ <;> try cases hh
      exact hF ⟨hal, q, .ntfn, hp, Or.inr (Or.inr ⟨rfl, hw⟩), hin⟩
    · exact hF ⟨hal, q, .reply, hp, Or.inl rfl, hin⟩
  · have := J.sys.ent.heap.disj p k q kq hp hq (Ne.symm e)
    unfold InObj at hin hinq
    omega

/-- An IPC word is not a word of a typed slot. -/
theorem JStage3A.ipc_slot_offA {y b : U64} (hy : IsSlotA Z.th y) (y1 : y.val ≤ b.val) (y2 : b.val < y.val + 32) :
    ¬ IpcObjWA N E Rp b := by
  intro hw
  have P := J.sr.place
  obtain ⟨e, len, he, e1, e2⟩ := J.ipc_thA hw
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

/-- **The VSpace, Stage-2 and unmapped-table words are not written** (widened write set). -/
theorem JStage3A.vsr_offStepNA {Pt Ub : Set U64}
    (vr : VrOK H.omega H.frame H.scs H.scBits OS Z.V Ub (L.ksb s) Pt) {b : U64} (h : VsR (L.ksb s) Pt b)
    (hna : ¬ AsW (L.ksb s) b) : ¬ SchedStepNWA (st := st) N E Rp Z m σ s b :=
  fun hw => hw.elim (J.vsr_offStepA vr h hna) (J.ipc_omegaA (vr.om b h) (vr.sg b h))

/-- **An `OS` slot word is not written** (widened write set). -/
theorem JStage3A.os_offStepNA {b : U64} (hb : Aligned b) (h : InOS OS b) :
    ¬ SchedStepNWA (st := st) N E Rp Z m σ s b := by
  intro hw
  rcases hw with hw | hw
  · exact J.os_offStepA hb h hw
  · obtain ⟨Q, R', q⟩ := J.sys.ent.bxi.1
    have cap : W7.CapW H.tcbs H.omega H.frame b := inOS_capw J.sys.ent.os hb h
    rcases cap with ⟨t, ht, K, hK, e⟩ | ⟨hΩ, hF⟩
    · have ev : b.val = t.val + K.val := by rw [e]; exact field_val (q.tcbs t ht) (K := K) (by omega)
      exact J.ipc_off_hobjA (v := t) (kv := .tcb) ht (by simp)
        ⟨by omega, by simp only [HKind.bits]; omega⟩ hw
    · exact J.ipc_omegaA hΩ hF hw

/-- **A word inside a typed slot is not written** (widened write set). -/
theorem JStage3A.slot_offStepNA {y b : U64} (hy : IsSlotA Z.th y) (y1 : y.val ≤ b.val) (y2 : b.val < y.val + 32) :
    ¬ SchedStepNWA (st := st) N E Rp Z m σ s b :=
  fun hw => hw.elim (J.slot_offStepA hy y1 y2) (J.ipc_slot_offA hy y1 y2)

/-- **A word of a TCB at a VCPU link is not written** (widened write set). -/
theorem JStage3A.link_offStepNA {t K : U64} (ht : t ∈ Z.T) (hK : K = 3664#u64 ∨ K = 3672#u64) :
    ¬ SchedStepNWA (st := st) N E Rp Z m σ s (wa t K) := by
  intro hw
  rcases hw with hw | hw
  · exact J.link_offStepA ht hK hw
  · have hfit := (J.sr.core.tcbs t ht).fits
    have hKv : K.val = 3664 ∨ K.val = 3672 := by rcases hK with rfl | rfl <;> simp
    have hv : (wa t K).val = t.val + K.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have htH : H t = some .tcb := by
      have : t ∈ H.tcbs := by rw [J.tcbs]; exact ht
      exact this
    exact J.ipc_off_hobjA (v := t) (kv := .tcb) htH (by simp) ⟨by omega, by simp only [HKind.bits]; omega⟩ hw

/-- **An IRQ-state word is not written** (widened write set). -/
theorem JStage3A.irq_offStepNA {i : U64} (hi : i.val < 5376) :
    ¬ SchedStepNWA (st := st) N E Rp Z m σ s (irqWordA (L.ksb s) i) := by
  intro hw
  rcases hw with hw | hw
  · exact J.irq_offStepA hi hw
  · have hv := irqWordA_val J.sr.ksFit hi
    have hksz : ksSizeA = 788736 := rfl
    have := J.ipc_ksA hw
    omega

/-- **An ASID-table word is not written** (widened write set). -/
theorem JStage3A.asid_offStepNA {b : U64} (h1 : (L.ksb s).val + 772352 ≤ b.val)
    (h2 : b.val < (L.ksb s).val + 773376) : ¬ SchedStepNWA (st := st) N E Rp Z m σ s b := by
  intro hw
  rcases hw with hw | hw
  · exact J.asid_offStepA h1 h2 hw
  · have hksz : ksSizeA = 788736 := rfl
    have := J.ipc_ksA hw
    omega

/-- (record edit #8b-B1) A domain-schedule word is not written (widened write set). -/
theorem JStage3A.dom_offStepNA {b : U64} (hd : DomW (L.ksb s) b) :
    ¬ SchedStepNWA (st := st) N E Rp Z m σ s b := by
  intro hw
  rcases hw with hw | hw
  · exact J.dom_offStepA hd hw
  · have hksz : ksSizeA = 788736 := rfl
    have := J.ipc_ksA hw
    unfold DomW at hd
    omega

/-- (record edit B2) The current core's IPI-pair words are not written (widened write set). -/
theorem JStage3A.ipi_offStepNA {o : U64} (ho : o.val = 120 ∨ o.val = 128) :
    ¬ SchedStepNWA (st := st) N E Rp Z m σ s (L.nodeAt s (L.cpu s) o) := by
  intro hw
  rcases hw with hw | hw
  · exact J.ipi_offStepA ho hw
  · have hksz : ksSizeA = 788736 := rfl
    obtain ⟨hv, hcl⟩ := J.sr.toSchedSRN.ipi_val ho
    have := J.ipc_ksA hw
    omega

/-- `OSKeep` across a scheduler step that may write IPC objects. -/
theorem JStage3A.osKeep_stepNA {s' : S} (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) :
    OSKeep st OS s s' := by
  intro y hy
  have hfit := J.sys.ent.os.fit y hy
  have al0 := J.sys.ent.os.al0 hy
  have key : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa y o) = L.mem s (wa y o) := by
    intro o o1 o2
    have hv : (wa y o).val = y.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hal : Aligned (wa y o) := J.sys.ent.os.al hy o1 o2
    exact w.mem_eq hal (J.os_offStepNA hal ⟨y, hy, by omega, by omega⟩)
  have e0 : wa y 0#u64 = y := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
  exact ⟨by have := key 0#u64 (by simp) (by simp); rwa [e0] at this, key 8#u64 (by simp) (by simp),
    key 16#u64 (by simp) (by simp), key 24#u64 (by simp) (by simp)⟩

end off

/-- **Extra words a step may write**: off the footprint the record keeps (the `OS` slots, the typed slots, the TCBs'
VCPU links, the IRQ-state words, the VSpace relation's words, the table pages and the VCPU words). -/
structure XOffA (Z : XSetsA) (H : Heap) (OS : Set U64) (s : S) (X : U64 → Prop) : Prop where
  os : ∀ b, X b → ¬ InOS OS b
  slot : ∀ y b, IsSlotA Z.th y → y.val ≤ b.val → b.val < y.val + 32 → ¬ X b
  link : ∀ t ∈ Z.T, ∀ K : U64, K = 3664#u64 ∨ K = 3672#u64 → ¬ X (wa t K)
  irq : ∀ i : U64, i.val < 5376 → ¬ X (irqWordA (L.ksb s) i)
  vs : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → ¬ X b
  page : ∀ p, SchedPageA st Z OS s p → ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ¬ X (wa p o)
  vcw : ∀ v ∈ Z.V, ∀ o : U64, o.val = 0 ∨ o.val = 24 → ¬ X (wa v o)
  /-- (record edit #8b-B1) The domain-schedule words. -/
  dom : ∀ b, DomW (L.ksb s) b → ¬ X b
  /-- (record edit B2) The current core's IPI-pair words. -/
  ipi : ∀ o : U64, (o.val = 120 ∨ o.val = 128) → ¬ X (L.nodeAt s (L.cpu s) o)

set_option maxHeartbeats 1000000 in
/-- The dead reply objects stay unlinked across a step with `QBlkA`'s `rt`. -/
theorem JStage3A.hrt_qblkA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s : S}
    {a : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState} {E' N' : Set Fl4SpecA64.ObjRef}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    (Qk : QBlkA E' N' σ σ') :
    ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ x, σ'.kheap (specPtr r) = some (.reply x) → x.replyTcb = none :=
  fun r hr hd x hx => by
    obtain ⟨y, hy, k⟩ := Qk.rt _ x hx
    exact k (J.deadExt.replyTcb r hr hd y hy)

/-- **`JStage3A` across a scheduler or IPC-object step that may also write words `X`** off the footprint (`XOffA`),
with user memory kept on the free untyped (J10): `of_schedWrN`'s body. The reply stacks may change (`stack'`), the
dead reply objects staying off them (`hdr`). -/
theorem JStage3A.of_schedWrXSS {Ac' : Set U64} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    {X : U64 → Prop} (XO : XOffA (st := st) Z H OS s X)
    (hXvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → ¬ X b) (bufAl : UtBufAlA Z.T σ')
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ X b)) (HS : SpecSchedA σ σ')
    (SSz : SSzA σ σ') (Qk : QBlkRA (specPtr '' E) (specPtr '' N) σ σ')
    (hrt : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ x, σ'.kheap (specPtr r) = some (.reply x) → x.replyTcb = none)
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x) (har : AR a' Z.hw)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (sys : SysInvA st H Z.Cs OS U Ac' Pp Tb Lv ia ie s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    {stack' : U64 → List U64} (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (bufCover : BufCover st Z.T Bf s' σ')
    (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (symL : SymL st H Z.Cs s')
    (schedValid : SchedValidA σ')
    (vcX : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ¬ X (wa v o))
    (j5 : J5 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (j7 : J7A st Rj { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack' κ n J5 (J7A st Rj) s' a' σ' m := by
  have hk := w.1
  have hc := w.2.1
  have osk : OSKeep st OS s s' := OSKeep.of_off J.sys.ent.os w fun y hy o o1 o2 h => by
    have hv : (wa y o).val = y.val + o.val := by
      have := J.sys.ent.os.fit y hy
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have hin : InOS OS (wa y o) := ⟨y, hy, by omega, by omega⟩
    exact h.elim (J.os_offStepNA (J.sys.ent.os.al hy o1 o2) hin) fun hx => XO.os _ hx hin
  have capE : ∀ u ∈ OS, capA st s' u = capA st s u := fun u hu => by
    unfold capA; rw [(osk u hu).1, (osk u hu).2.1]
  have keep : ∀ b, Aligned b → ¬ SchedStepNWA (st := st) N E Rp Z m σ s b → ¬ X b → L.mem s' b = L.mem s b :=
    fun b hb hn hx => w.mem_eq hb fun h => h.elim hn hx
  obtain ⟨Pt, Ub, vr, -, arm, -, -, -, -, link, apart, -⟩ := J.j7
  have P := J.sr.place
  have hT : ∀ t ∈ Z.T, t ∈ H.tcbs := fun t ht => by rw [J.tcbs]; exact ht
  -- the page words
  have vsr : ∀ b, VsR (L.ksb s) Pt b → ¬ X b → L.mem s' b = L.mem s b := fun b hb hx => by
    refine keep _ (vr.al _ hb) ?_ hx
    by_cases h : AsW (L.ksb s) b
    · obtain ⟨o, o1, o2, -, e⟩ := h
      have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
      have ev : b.val = (L.ksb s).val + o.val := by
        rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
      exact J.asid_offStepNA (by omega) (by omega)
    · exact J.vsr_offStepNA vr hb h
  have vsfoot : ∀ b, VsFootA Z.Pp Z.S1 Z.Y (L.ksb s) b → L.mem s' b = L.mem s b := fun b hb => by
    refine vsr b ?_ (XO.vs b hb)
    rcases hb.vsR with ⟨p, hp, h⟩ | h
    · refine Or.inl ⟨p, link p ?_, h⟩
      rcases hp with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
    · exact Or.inr h
  have word : ∀ p, SchedPageA st Z OS s p → ∀ i : U64, i.val < 512 → L.mem s' (peAF p i) = L.mem s (peAF p i) :=
    fun p hp i hi => by
      refine vsr _ (Or.inl ⟨p, link p hp, core.num.U64.wrapping_mul i 8#u64, ?_, ?_, rfl⟩)
        (XO.page p hp (core.num.U64.wrapping_mul i 8#u64) (by rw [wm8_valA hi]; omega) (by rw [wm8_valA hi]; omega))
      · rw [wm8_valA hi]; omega
      · rw [wm8_valA hi]; omega
  have extfoot : ∀ b, ExtFootE Z.X Z.Y Z.T2 b → L.mem s' b = L.mem s b := fun b hb => by
    cases hb with
    | s2lo r i hr hi => exact word r (Or.inr (Or.inr (Or.inr (Or.inl hr)))) i hi
    | s2hi r i hr hi => exact word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))))) i hi
    | s2pt t i ht hi => exact word t (Or.inr (Or.inr (Or.inl ht))) i hi
    | wl0 y hy => exact word y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) _ (by simp)
    | wlo y i hy hi => exact word y (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))) i (by omega)
  -- the VCPU words
  have vcw : ∀ v ∈ Z.V, ∀ o : U64, o.val = 0 ∨ o.val = 24 → L.mem s' (wa v o) = L.mem s (wa v o) := by
    intro v hv o ho
    have hH := arm.vh v hv
    have hfit := J.sys.ent.heap.fits v _ hH
    have hal := J.sys.ent.heap.align v _ hH
    simp only [HKind.bits] at hfit hal
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa v o) := by show _ % 8 = 0; rw [ev]; omega
    have inObj : InObj v (.other 12) (wa v o) := by
      unfold InObj; simp only [HKind.bits]; omega
    have hsc : ∀ c ∈ H.scs, ¬ InSC c (H.scBits c) (wa v o) := by
      rintro c ⟨z, hz⟩ ⟨c1, c2⟩
      have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
      have ne : v ≠ c := fun h => by rw [h, hz] at hH; cases hH
      have := J.sys.ent.heap.disj v _ c _ hH hz ne
      simp only [HKind.bits] at this
      rw [e] at c2
      omega
    have hg : ∀ g : U64, g.val < 223488 → wa (L.ksb s) g ≠ wa v o := by
      intro g hg e
      exact apart _ ⟨v, hv, o, by omega, by omega, rfl⟩ g hg e
    exact keep _ al (fun hw => hw.elim
      (J.omega_offStepA ⟨al, v, _, hH, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), inObj⟩ hsc hg)
      (J.ipc_off_hobjA hH (by simp) inObj)) (XO.vcw v hv o ho)
  have vcwAll : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 ∧ o.val % 8 = 0 → L.mem s' (wa v o) = L.mem s (wa v o) := by
    intro v hv o ⟨ho1, ho2⟩
    have hH := arm.vh v hv
    have hfit := J.sys.ent.heap.fits v _ hH
    have hal := J.sys.ent.heap.align v _ hH
    simp only [HKind.bits] at hfit hal
    have ev : (wa v o).val = v.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have al : Aligned (wa v o) := by show _ % 8 = 0; rw [ev]; omega
    have inObj : InObj v (.other 12) (wa v o) := by
      unfold InObj; simp only [HKind.bits]; omega
    have hsc : ∀ c ∈ H.scs, ¬ InSC c (H.scBits c) (wa v o) := by
      rintro c ⟨z, hz⟩ ⟨c1, c2⟩
      have e : H.scBits c = z := by unfold Heap.scBits; rw [hz]
      have ne : v ≠ c := fun h => by rw [h, hz] at hH; cases hH
      have := J.sys.ent.heap.disj v _ c _ hH hz ne
      simp only [HKind.bits] at this
      rw [e] at c2
      omega
    have hg : ∀ g : U64, g.val < 223488 → wa (L.ksb s) g ≠ wa v o := by
      intro g hg e
      exact apart _ ⟨v, hv, o, by omega, by omega, rfl⟩ g hg e
    exact keep _ al (fun hw => hw.elim
      (J.omega_offStepA ⟨al, v, _, hH, Or.inr (Or.inr (Or.inl ⟨12, rfl⟩)), inObj⟩ hsc hg)
      (J.ipc_off_hobjA hH (by simp) inObj)) (vcX v hv o ho1 ho2)
  have slotw : ∀ y, IsSlotA Z.th y → ∀ x, (x = y ∨ x = wa y 8#u64 ∨ x = wa y 16#u64 ∨ x = wa y 24#u64) →
      L.mem s' x = L.mem s x := by
    intro y hy x hx
    obtain ⟨a32, f32⟩ := hy.al32 P
    have hv : ∀ o : U64, o.val < 32 → (wa y o).val = y.val + o.val := fun o ho => by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have key : x.val % 8 = 0 ∧ y.val ≤ x.val ∧ x.val < y.val + 32 := by
      rcases hx with rfl | rfl | rfl | rfl
      · omega
      all_goals
        rw [hv _ (by simp)]; simp; omega
    exact keep _ key.1 (J.slot_offStepNA hy key.2.1 key.2.2) (XO.slot y _ hy key.2.1 key.2.2)
  have cnw : ∀ y, SlotWA Z.th y → IsSlotA Z.th y := fun y hy => by
    rcases hy with h | h
    · exact h
    · obtain ⟨p, r, hp, idx, hl, rfl⟩ := h
      obtain ⟨e, hb, -⟩ := cn_slotV P hp hl
      exact ⟨p, Or.inl ⟨r, hp, blvA idx, hb, e⟩⟩
  have tcbl : ∀ t ∈ Z.T, ∀ K : U64, K = 3664#u64 ∨ K = 3672#u64 → L.mem s' (wa t K) = L.mem s (wa t K) := by
    intro t ht K hK
    have hta := J.sr.core.tcbs t ht
    refine keep _ (field_aligned (K := K) hta ?_ ?_) (J.link_offStepNA ht hK) (XO.link t ht K hK)
    all_goals rcases hK with rfl | rfl <;> simp
  have mem : SchedKeepMemA (st := st) Z s s' :=
    { ksb := hk
      cpu := hc
      slot := fun y hy x hx => slotw y (cnw y hy) x hx
      tcbW := fun t ht => ⟨tcbl t ht _ (Or.inl rfl), tcbl t ht _ (Or.inr rfl)⟩
      vcW := fun v hv => by
        have e0 : wa v 0#u64 = v := by apply UScalar.eq_of_val_eq; rw [wa_valm]; simp
        have h0 := vcw v hv 0#u64 (Or.inl (by simp))
        rw [e0] at h0
        exact ⟨h0, vcw v hv _ (Or.inr (by simp))⟩
      irqW := fun i hi => by
        refine keep _ ?_ (J.irq_offStepNA hi) (XO.irq i hi)
        have := irqWordA_val J.sr.ksFit hi
        have := J.sr.toSchedSRN.ksb_al
        show _ % 8 = 0
        omega
      vs := vsfoot
      ext := extfoot }
  -- the node cursors
  have nodes : ∀ c ∈ Z.Cs,
      L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) ∈ Z.T ∧ L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) ∈ Z.C ∧
      L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) ∈ Z.T := by
    intro c hcs
    refine ⟨?_, ?_, ?_⟩
    · have e : L.mem s' (L.nodeAt s' c layout.node.IDLE_THREAD) = L.mem s (L.nodeAt s c layout.node.IDLE_THREAD) :=
        specPtr_inj ((sr.sch.idleOf c hcs).symm.trans (J.sr.sch.idleOf c hcs))
      rw [e]; exact J.j.1.idleT c hcs
    · have e : L.mem s' (L.nodeAt s' c layout.node.IDLE_SC) = L.mem s (L.nodeAt s c layout.node.IDLE_SC) :=
        specPtr_inj ((sr.sch.idleScOf c hcs).symm.trans (J.sr.sch.idleScOf c hcs))
      rw [e]; exact J.j.1.idleC c hcs
    · by_cases h : c = L.cpu s
      · have := sr.curT
        unfold LawfulStore.curW at this
        rw [hc, ← h] at this
        exact this
      · have hne : c.val ≠ m.curCore := fun e => h (UScalar.eq_of_val_eq (e.trans J.sr.sch.core))
        have h1 := sr.sch.curOfW c hcs
        rw [show ({ Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } : XSetsA).curOf = curOf from rfl,
          hcurOf _ hne] at h1
        have e : L.mem s' (L.nodeAt s' c layout.node.CUR_THREAD) = L.mem s (L.nodeAt s c layout.node.CUR_THREAD) :=
          specPtr_inj (h1.symm.trans (J.sr.sch.curOfW c hcs))
        rw [e]; exact J.j.1.curT c hcs
  have st' : StEqA Z.T (L.mem s') σ' := fun _ ht _ hx => (ep.at_tcb ht hx).st
  have jx := JAtZAX.of_sched J.j (a' := a') (Q := Q) (R := Rl) (curOf := curOf) (curScOf := curScOf) mem HS har
    (sr.sch.withSt st') sr.rest (fun c h => (nodes c h).1) (fun c h => (nodes c h).2.1)
    (fun c h => (nodes c h).2.2) sr.cscAll
  have free : ∀ dev x, UtFreeA st OS s' dev x → UtFreeA st OS s dev x := by
    rintro dev x ⟨u, hu, q, b, fi, d, hcap, h⟩
    exact ⟨u, hu, q, b, fi, d, (capE u hu).symm.trans hcap, h⟩
  have dead : ∀ k p, DeadA st OS k s' p → DeadA st OS k s p := fun k p h u hu hp => by
    have := h u hu
    rw [capE u hu] at this
    exact this hp
  have nsc : ∀ {p : Fl4SpecA64.ObjRef}, σ.kheap p = none → σ'.kheap p = none := fun {p} h => by
    rcases HS.kh p with e | ⟨x, _, e1, -⟩ | ⟨o, o', e1, -, -⟩
    · rw [e]; exact h
    · rw [h] at e1; cases e1
    · rw [h] at e1; cases e1
  have keepE : ∀ {q : Fl4SpecA64.ObjRef} {e : Fl4SpecA64.ExtArchObj Fl4SpecA64.PTE},
      σ.kheap q = some (.archObj (.ext e)) → σ'.kheap q = some (.archObj (.ext e)) := fun h1 =>
    HS.keep h1 (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
  have unmS2 : ∀ u ∈ OS, ∀ p a v, capA st s u = .Ept p 0#u64 false a v → UnmS2RootA st s σ p →
      UnmS2RootA st s' σ' p := by
    intro u hu p a v hc U
    obtain ⟨es, h1, h2⟩ := U.spec
    refine { inv := fun i hi => ?_, spec := ⟨es, keepE h1, h2⟩ }
    by_cases hlo : i.val < 512
    · rw [word p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inl ⟨a, v, hc⟩))⟩))))))) i hlo]
      exact U.inv i hi
    · obtain ⟨j, hj, e⟩ := peAF_hiA p i (by omega) hi
      rw [e, word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, a, v, hc, rfl⟩)))⟩))))))) j hj, ← e]
      exact U.inv i hi
  have unmHv : ∀ u ∈ OS, ∀ y a, capA st s u = .HighVSpace y false a → UnmHiRootA st s σ y →
      UnmHiRootA st s' σ' y := by
    intro u hu y a hc U
    obtain ⟨l1, h1, h2⟩ := U.spec
    exact { inv := fun i hi => by
              rw [word _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, hc, rfl⟩)))⟩))))))) i hi]
              exact U.inv i hi
            spec := ⟨l1, keepE h1, h2⟩ }
  have unm : ∀ ty p, SchedPageA st Z OS s p → UnmTabA st Z m s σ ty p →
      UnmTabA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m s' σ' ty p := by
    intro ty p hp U1
    obtain ⟨tb, h1, h2, h3⟩ := U1.spec
    exact
      { inv := fun i hi => by rw [word p hp i hi]; exact U1.inv i hi
        spec := ⟨tb, HS.keep h1 (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e), h2, h3⟩
        off := ⟨fun i hi h => U1.off.mem i hi (footA_schedA hk hc h), U1.off.obj⟩ }
  exact
    { sys := sys
      j := jx
      tcbs := J.tcbs
      scs := J.scs
      sq := sq
      ap := by
        have e : L.ksb s' = L.ksb s := hk
        rw [e]; exact { J.ap with }
      pp := J.pp
      s1 := J.s1
      ko := by rw [hk]; exact J.ko
      ptH := J.ptH
      tabInj := by rw [HS.asid]; exact J.tabInj
      poolOff := poolOff
      objAlloc := ObjAllocA.keep (Z := Z) J.objAlloc osk
      idleAnchor := IdleAnchorOffA.keep J.idleAnchor osk
      vsVc := by rw [hk]; exact J.vsVc
      sr := sr
      scCov := scCov
      scSize := fun c hcm x k h => by
        obtain ⟨y, hy⟩ := SSz _ x k h
        exact J.scSize c hcm y k hy
      ep := ep
      ntfn := ntfn
      reply := reply
      bufCover := bufCover
      bufNative := fun t ht => by
        have hsl : IsSlotA Z.th (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) :=
          ⟨t, Or.inr ⟨(J.sr.thT t).2 ht, 2, by unfold tcbSlotsA; omega, rfl⟩⟩
        have e : capAtA (L.mem s') (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) =
            capAtA (L.mem s) (slotAddrA (specPtr t) (BitVec.ofNat 64 2)) := by
          unfold capAtA
          rw [slotw _ hsl _ (Or.inl rfl), slotw _ hsl _ (Or.inr (Or.inl rfl))]
        rw [e]; exact J.bufNative t ht
      iplaced := J.iplaced
      ipcPlace := J.ipcPlace
      idleNoFault := idleNoFault
      mcp := mcp
      yieldRel := yieldRel
      sinv := sinv
      setsInH := { J.setsInH with }
      utIpc := J.utIpc
      ipcTh := J.ipcTh
      deadExt :=
        { vcpu := fun v hv hd x hx => J.deadExt.vcpu v hv (dead _ v hd) x
            (HS.back hx (fun _ e => by cases e) (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
          reply := fun r hr hd => hdr r hr (dead _ r hd)
          asid := fun i p h hd => J.deadExt.asid i p (by rw [HS.asid] at h; exact h) (dead _ p hd)
          tvcpu := fun t ht hd => by
            rw [tcbl t ht 3664#u64 (Or.inl rfl)]
            exact J.deadExt.tvcpu t ht (dead _ t hd)
          vcDeadRun := fun v hv hd => by
            rw [vcw v hv 24#u64 (Or.inr (by simp))]
            exact J.deadExt.vcDeadRun v hv (dead _ v hd)
          replyTcb := fun r hr hd x hx => hrt r hr (dead _ r hd) x hx }
      specFree :=
        { heap := fun p h => nsc (J.specFree.heap p (free _ _ h))
          cdt := fun x y h p hf => J.specFree.cdt x y (by rw [HS.cdt] at h; exact h) p (free _ _ hf)
          orig := fun x h p hf => J.specFree.orig x (by rw [HS.orig] at h; exact h) p (free _ _ hf) }
      utBlk := fun u hu q b fi d h => J.utBlk u hu q b fi d ((capE u hu).symm.trans h)
      unmPt :=
        { pt := fun u hu p asid va h => by
            have h0 := (capE u hu).symm.trans h
            exact unm _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨u, hu, Or.inl ⟨_, _, _, h0⟩⟩))))))) (J.unmPt.pt u hu p asid va h0)
          vs := fun u hu p asid h => by
            have h0 := (capE u hu).symm.trans h
            exact unm _ p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨u, hu, Or.inr (Or.inl ⟨_, _, h0⟩)⟩))))))) (J.unmPt.vs u hu p asid h0)
          s2 := fun u hu p asid va h => by
            have h0 := (capE u hu).symm.trans h
            exact unmS2 u hu p asid va h0 (J.unmPt.s2 u hu p asid va h0)
          hv := fun u hu p asid h => by
            have h0 := (capE u hu).symm.trans h
            exact unmHv u hu p asid h0 (J.unmPt.hv u hu p asid h0) }
      tabS1 := fun q hq =>
        ⟨fun i hi h => (J.tabS1 q hq).mem i hi (footA_schedA hk hc h), (J.tabS1 q hq).obj⟩
      tabExt :=
        ⟨fun q hq i hi h => J.tabExt.mem q hq i hi (by
          exact footA_schedA (Z := extZA Z) hk hc h), J.tabExt.obj⟩
      specZero := fun x h => (hz x (free _ _ h)).trans (J.specZero x (free _ _ h))
      origLive := fun x h => J.origLive x (by rw [HS.orig] at h; exact h)
      nullOrig := fun sl h => by
        rw [HS.orig]
        exact J.nullOrig sl (by rw [← SpecSchedA.specCapAt HS sl]; exact h)
      thPos := fun p z h => J.thPos p z h
      frBase := J.frBase.keepOS osk
      devFr := J.devFr.keepA capE fun p dev pg h => HS.keep h (fun _ e => by cases e)
        (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
      finCov := J.finCov.keepA
        (fun q r cs h => HS.back h (fun _ e => by cases e)
          (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
        (fun q x h => HS.tcbBack h)
      idleAll := J.idleAll.keepA
        (fun c hcs => specPtr_inj ((sr.sch.idleOf c hcs).symm.trans (J.sr.sch.idleOf c hcs)))
        (fun c hcs => specPtr_inj ((sr.sch.idleScOf c hcs).symm.trans (J.sr.sch.idleScOf c hcs)))
      ipcHeapCov := J.ipcHeapCov
      zombieNoVcpu := J.zombieNoVcpu.keepA capE J.zombieTcb
        fun t ht => tcbl t (J.tcbs ▸ ht) 3664#u64 (Or.inl rfl)
      zombieTcb := J.zombieTcb.keepA capE
      bufOff := J.bufOff.keepA (Z := Z) (Z' := { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf })
        hk rfl rfl rfl rfl rfl rfl rfl capE
      vsOk := by
        have e := (utVsPt_keepA J.sys.ent.vs hk (fun b hb => by
          refine keep b (J.vsOk.al b hb) ?_ (hXvs b hb)
          by_cases h : AsW (L.ksb s) b
          · obtain ⟨o, o1, o2, -, e⟩ := h
            have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
            have ev : b.val = (L.ksb s).val + o.val := by
              rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
            exact J.asid_offStepNA (by omega) (by omega)
          · exact J.vsr_offStepNA J.vsOk hb h)).2
        unfold UtVsOkA
        rw [show L.ksb s' = L.ksb s from hk, e]
        exact J.vsOk
      domOK := J.domOK.keepS J.sr.toSchedSRN Qk.dom hk hc (fun b hb hd => w.mem_eq hb fun h => h.elim (J.dom_offStepNA hd) (XO.dom b hd))
      ipiZero := J.ipiKeepOf w fun o ho h => h.elim (J.ipi_offStepNA ho) (XO.ipi o ho)
      bufVs := by
        have e := (utVsPt_keepA J.sys.ent.vs hk (fun b hb => by
          refine keep b (J.vsOk.al b hb) ?_ (hXvs b hb)
          by_cases h : AsW (L.ksb s) b
          · obtain ⟨o, o1, o2, -, e⟩ := h
            have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
            have ev : b.val = (L.ksb s).val + o.val := by
              rw [e, wa_valm]; exact Nat.mod_eq_of_lt (by omega)
            exact J.asid_offStepNA (by omega) (by omega)
          · exact J.vsr_offStepNA J.vsOk hb h)).2
        rw [show L.ksb s' = L.ksb s from hk, e]
        exact J.bufVs
      bufAl := bufAl
      zombieBnd := J.zombieBnd.keepA capE
      devUtOff := J.devUtOff.keepA (Z := Z) capE hk (fun _ _ h => h) rfl
      sidle := sidle
      capTy := J.capTy.keepA capE
      scCpu := J.scCpu
      scNZ := J.scNZ
      vcRun := J.vcRun.keepA (fun t ht => tcbl t ht 3664#u64 (Or.inl rfl)) (fun v hv => vcw v hv 24#u64 (Or.inr (by simp)))
        (fun v hv => by
          have h0 := vcw v hv 0#u64 (Or.inl (by simp))
          rwa [wa_zeroVcA] at h0)
        (fun t ht => tcbl t ht 3672#u64 (Or.inr rfl))
      vcSym1 := J.vcSym1.keepA J.vcRun (fun t ht => tcbl t ht 3664#u64 (Or.inl rfl)) (fun v hv => by
        have h0 := vcw v hv 0#u64 (Or.inl (by simp))
        rwa [wa_zeroVcA] at h0)
      runVcpu := runVcpu
      vcSym2 := J.vcSym2.keepA J.vcRun (fun v hv => vcw v hv 24#u64 (Or.inr (by simp)))
        (fun t ht => tcbl t ht 3672#u64 (Or.inr rfl))
      blkQ := blkQ
      heapWin := J.heapWin
      coresAll := J.coresAll
      ptCapIn := PtCapInA.of_capsA J.ptCapIn rfl (fun _ h => h) (fun _ h => h)
        (fun y hy => Or.inl (by
          unfold capAtA; rw [slotw y hy _ (Or.inl rfl), slotw y hy _ (Or.inr (Or.inl rfl))]))
      symL := symL
      fhOK := fun t ht => by
        have hy := isSlot_fhA ((J.sr.thT t).2 ht)
        have e : capA st s' (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) =
            capA st s (slotIdx t layout.tcb.SLOT_FAULT_HANDLER) := by
          unfold capA; rw [slotw _ hy _ (Or.inl rfl), slotw _ hy _ (Or.inr (Or.inl rfl))]
        rw [e]; exact J.fhOK t ht
      vfh := J.vfh.keepW (fun t ht => (J.sr.thT t).2 ht) fun y hy => by
        unfold capA; rw [slotw y hy _ (Or.inl rfl), slotw y hy _ (Or.inr (Or.inl rfl))]
      zwf := DelInvA.keepW J.zwf fun y hy => by
        unfold capA; rw [slotw y hy _ (Or.inl rfl), slotw y hy _ (Or.inr (Or.inl rfl))]
      schedValid := schedValid
      utWin := J.utWin.keepA capE
      devWin := J.devWin.keepA capE
      vcBack := vcBack_keepA J.vcRun.vtcb (fun v hv => by
          have h0 := vcw v hv 0#u64 (Or.inl (by simp))
          rwa [wa_zeroVcA] at h0) (fun t ht => tcbl t ht 3664#u64 (Or.inl rfl)) J.vcBack
      runBack := runBack_keepA J.vcRun.run (fun t ht => tcbl t ht 3672#u64 (Or.inr rfl))
        (fun v hv => vcw v hv 24#u64 (Or.inr (by simp))) J.runBack
      vcSnap := J.vcSnap.keepA (fun v hv o h1 h2 => vcwAll v hv o ⟨h1, h2⟩)
        (fun v _ x hx => HS.back hx (fun _ e => by cases e)
          (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
      vcOS := J.vcOS
      userFr := J.userFr.keepA capE (fun _ _ e => e) fun p dev pg h => HS.keep h (fun _ e => by cases e)
        (fun e => by rcases e with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
      frTh := J.frTh.keepA capE fun _ _ e => e
      bfSpec := J.bfSpec
      curVcpuNone := HS.vcur.trans J.curVcpuNone
      ipcSorted := Qk.sorted
      activeReplyScs := Qk.act J.activeReplyScs
      j5 := j5
      j7 := j7 }


set_option maxHeartbeats 1000000 in
/-- `of_schedWrXSS` for a step shrinking the endpoint and notification queues (`QSendA`). -/
theorem JStage3A.of_schedWrXS {Ac' : Set U64} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    {X : U64 → Prop} (XO : XOffA (st := st) Z H OS s X)
    (hXvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → ¬ X b) (bufAl : UtBufAlA Z.T σ')
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ X b)) (HS : SpecSchedA σ σ')
    (SSz : SSzA σ σ') (Qk : QSendA σ σ')
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x) (har : AR a' Z.hw)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (sys : SysInvA st H Z.Cs OS U Ac' Pp Tb Lv ia ie s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    {stack' : U64 → List U64} (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (hdr : ∀ r ∈ Rp, DeadA st OS .reply s r → ∀ c ∈ Z.C, r ∉ stack' c)
    (bufCover : BufCover st Z.T Bf s' σ')
    (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (symL : SymL st H Z.Cs s')
    (schedValid : SchedValidA σ')
    (vcX : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ¬ X (wa v o))
    (j5 : J5 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (j7 : J7A st Rj { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack' κ n J5 (J7A st Rj) s' a' σ' m :=
  JStage3A.of_schedWrXSS (J := J) (XO := XO) (hXvs := hXvs) (bufAl := bufAl) (w := w) (HS := HS) (SSz := SSz)
    (hz := hz) (har := har) (hcurOf := hcurOf) (sys := sys) (sq := sq) (poolOff := poolOff) (sr := sr)
    (scCov := scCov) (ep := ep) (ntfn := ntfn) (reply := reply) (hdr := hdr) (bufCover := bufCover)
    (idleNoFault := idleNoFault) (mcp := mcp) (yieldRel := yieldRel) (sinv := sinv) (sidle := sidle)
    (runVcpu := runVcpu) (blkQ := blkQ) (symL := symL) (schedValid := schedValid) (vcX := vcX) (j5 := j5)
    (j7 := j7)
    (Qk := (QSendA.toBlk J.ipcSorted Qk).toR) (hrt := J.hrt_qblkA (QSendA.toBlk J.ipcSorted Qk))

/-- `of_schedWrXS` with the reply stacks kept. -/
theorem JStage3A.of_schedWrX {Ac' : Set U64} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {stack' : U64 → List U64}
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    {X : U64 → Prop} (XO : XOffA (st := st) Z H OS s X)
    (hXvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → ¬ X b) (bufAl : UtBufAlA Z.T σ')
    (w : WritesIn st s s' (fun b => SchedStepNWA (st := st) N E Rp Z m σ s b ∨ X b)) (HS : SpecSchedA σ σ')
    (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hz : ∀ x : Fl4SpecA64.Word, UtFreeA st OS s (fun d => d = false) (fl4Ptr x).val →
      σ'.machineState.underlyingMemory x = σ.machineState.underlyingMemory x) (har : AR a' Z.hw)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k)
    (sys : SysInvA st H Z.Cs OS U Ac' Pp Tb Lv ia ie s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
    (bufCover : BufCover st Z.T Bf s' σ')
    (idleNoFault : IdleNoFaultA m σ')
    (mcp : McpRelA Z.T m (L.mem s') σ')
    (yieldRel : YieldRelA Z.T Z.C m (L.mem s') σ')
    (sinv : SInvXA σ' m n)
    (sidle : SIdleA σ' m n)
    (runVcpu : RunVcpuInv st Z.T s') (blkQ : BlkQueuedA Z.T E N (L.mem s') σ')
    (symL : SymL st H Z.Cs s')
    (schedValid : SchedValidA σ')
    (vcX : ∀ v ∈ Z.V, ∀ o : U64, o.val < 4096 → o.val % 8 = 0 → ¬ X (wa v o))
    (j5 : J5 { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (j7 : J7A st Rj { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c := by exact fun _ _ h => h) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack' κ n J5 (J7A st Rj) s' a' σ' m :=
  JStage3A.of_schedWrXS (J := J) (XO := XO) (reply := reply) (hdr := fun r hr hd c hc hm => J.deadExt.reply r hr hd c hc (hsub c r hm)) (hXvs := hXvs) (bufAl := bufAl)
    (w := w) (HS := HS) (SSz := SSz) (Qk := Qk.toSend) (hz := hz) (har := har) (hcurOf := hcurOf) (sys := sys) (sq := sq)
    (poolOff := poolOff) (sr := sr) (scCov := scCov) (ep := ep) (ntfn := ntfn) (bufCover := bufCover)
    (idleNoFault := idleNoFault) (mcp := mcp) (yieldRel := yieldRel) (sinv := sinv) (sidle := sidle)
    (runVcpu := runVcpu) (blkQ := blkQ) (symL := symL) (schedValid := schedValid) (vcX := vcX) (j5 := j5) (j7 := j7)

set_option maxHeartbeats 1000000 in
/-- **`JStage3A` across a scheduler or IPC-object step** (module docstring): the write set is `SchedStepNWA`. -/
theorem JStage3A.of_schedWrN {Ac' : Set U64} {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {J5 : JSlotA S} {Rj : Set U64 → JSlotA S} {s s' : S}
    {a a' : A} {σ σ' : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 (J7A st Rj) s a σ m)
    {stack' : U64 → List U64}
    {Q : U64 → U64 → List U64} {Rl : U64 → List U64} {curOf curScOf : Fl4SpecA64.CoreId → Fl4SpecA64.ObjRef}
    (w : WritesIn st s s' (SchedStepNWA (st := st) N E Rp Z m σ s)) (HS : SpecSchedA σ σ') (SSz : SSzA σ σ') (Qk : QKeepA σ σ')
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory) (har : AR a' Z.hw)
    (hcurOf : ∀ k, k ≠ m.curCore → curOf k = Z.curOf k) (bufAl : UtBufAlA Z.T σ')
    (sys : SysInvA st H Z.Cs OS U Ac' Pp Tb Lv ia ie s')
    (sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Rl)
    (poolOff : PoolOff st H Z.Cs OS s')
    (sr : SchedSRA st { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } m κ s' σ')
    (scCov : ScCovA Z.C m σ')
    (ep : EpStateRel Z.T E Rp Bf (L.mem s') σ')
    (ntfn : NtfnStateRel N Z.T (L.mem s') σ')
    (reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack')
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
    (j7 : J7A st Rj { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS s' σ' m)
    (hsub : ∀ c, ∀ r ∈ stack' c, r ∈ stack c := by exact fun _ _ h => h) :
    JStage3A st AR { Z with Q := Q, R := Rl, curOf := curOf, curScOf := curScOf } H OS U Ac' Pp Tb Lv ia ie N E Rp
      Bf stack' κ n J5 (J7A st Rj) s' a' σ' m  :=
  JStage3A.of_schedWrX (hsub := hsub) (symL := symL) (schedValid := schedValid) (vcX := fun _ _ _ _ _ h => h) J
    (X := fun _ => False)
    ⟨fun _ h => h.elim, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
      fun _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    (fun _ _ h => h) bufAl
    (w.mono fun _ h => Or.inl h) HS SSz Qk (fun x _ => by rw [hum]) har hcurOf sys sq poolOff sr scCov ep ntfn reply
    bufCover idleNoFault mcp yieldRel sinv sidle runVcpu blkQ j5 j7

end

end

end Fl4ProofsA64.P3
