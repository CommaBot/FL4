/-
P3 (aarch64, A64-P3 Stage 3, e5b): **the push arms (`recvPushA`, `recvPushDonA`) with the reply object possibly still linked
to a receive-blocked thread** (the reply may be linked to any thread).

After the cancel of `take_reply` (case (A) or (B), `CancelXA`: the cancelled thread is the only TCB that changes, the
sender queues and the notification objects are kept, the TCB / notification words are kept off the footprint):
* `Endp.FaultOKA.xport`, `BndOKA.xport`: the selectors at the new memory and heap.
* `RecvPreA.recvPushA_repA`, `RecvPreA.recvPushDonA_repA`.
* `JSyscallA.recvBlockRAnyA_repA`, `JSyscallA.recvPushA_repA`, `JSyscallA.recvPushDonA_repA`: the syscall-entry forms.

No named premise. New module.
-/
import Fl4ProofsA64.P3.Stage3RecvCancelA
import Fl4ProofsA64.P3.Stage3RecvPushA
import Fl4ProofsA64.P3.Stage3RecvPushDonA
import Fl4ProofsA64.P3.Stage3CancelFootOffA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4Spec Fl4SpecA64 Fl4ProofsA64.P3.Endp
open Fl4ProofsA64.P3.Sched Fl4ProofsA64.P3.Notif

local notation "wa" => core.num.U64.wrapping_add

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

/-- `FaultOKA` at another memory, from the two words it reads. -/
theorem Endp.FaultOKA.xport {s s1 : S} {snd : U64} {rbo : Option Fl4SpecA64.ObjRef} {x : Fl4SpecA64.Tcb}
    {f : Fl4SpecA64.Fault} (e1 : L.mem s1 (tTflA snd) = L.mem s (tTflA snd))
    (e2 : L.mem s1 (scA snd) = L.mem s (scA snd)) (h : Endp.FaultOKA (L := L) s snd rbo x f) :
    Endp.FaultOKA (L := L) s1 snd rbo x f := by
  cases f with
  | timeout _ => exact ⟨h.1, e2.trans h.2⟩
  | unknownSyscallException _ => exact h.imp_right (fun h' => by rw [e1]; exact h')
  | archFault af =>
    cases af with
    | vgicMaintenance idx => cases idx <;> exact h
    | _ => exact h
  | _ => exact h

/-- `BndOKA` at another memory and heap, from the notification words and the current thread's `scA` word. -/
theorem BndOKA.xport {N : Set U64} {m m1 : U64 → U64} {σ σ1 : Fl4SpecA64.State Unit} {t : U64}
    {xt : Fl4SpecA64.Tcb} {blk : Bool} (h : BndOKA N m σ t xt blk)
    (hn : ∀ n ∈ N, σ1.kheap (specPtr n) = σ.kheap (specPtr n)) (hw : ∀ n ∈ N, m1 (nScA n) = m (nScA n))
    (ht : m1 (scA t) = m (scA t)) : BndOKA N m1 σ1 t xt blk := by
  rcases h with h | ⟨n, hn', hb, hx⟩
  · exact Or.inl h
  · refine Or.inr ⟨n, hn', hb, fun xn hxn => ?_⟩
    rw [hn n hn'] at hxn
    obtain ⟨c1, c2⟩ := hx xn hxn
    refine ⟨c1, fun hb' => ?_⟩
    obtain ⟨b1, b2⟩ := c2 hb'
    exact ⟨b1, by rw [hw n hn', ht]; exact b2⟩

variable [J7PpA st (J7A st (J7R2A st ar nA))]

set_option maxHeartbeats 8000000 in
/-- **`recvPushA` with the reply possibly still linked to a receive-blocked thread** (the reply may be linked to any thread). -/
theorem RecvPreA.recvPushA_repA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply blk rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      y.tcbSchedContext ≠ none ∧ ∀ e' dd,
      y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
        (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
    (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f) ∨
      ∃ b, y.tcbFault = some (.timeout b))
    (htsc0 : ∀ x y, σ.kheap σ.curThread = some (.tcb x) → σ.kheap (specPtr sd) = some (.tcb y) →
      ¬ (y.tcbFault.elim false isTimeoutFault = true) → x.tcbSchedContext ≠ none) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk true σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ).1 ∨
        ∃ σ1, ∃ i : U64, cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (specRecvSendA σ1.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ1).1) := by
  by_cases h0 : L.mem s (Endp.rTcbA rr) = 0#u64
  · exact (J.recvPushA hA hPl hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr h0 hp hk hbn hsnd hsndF htsc0).monoA (fun _ h => Or.inl h)
  · have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    have hcT : L.curW s ∈ Z.T := J.sr.curT
    obtain ⟨xc, hk0, -⟩ := J.ep.tcb (L.curW s) hcT
    have hkc : σ.kheap σ.curThread = some (.tcb xc) := by rw [ct]; exact hk0
    have core := RecvPreA.cancelCoreXA J hA hPl rfl hCs hmb hmax htu (p := p) (badge := badge) (send := send)
      (grant := grant) (grantReply := grantReply) (blk := blk) (rg := rg) hrr h0
      (Out1 := fun σ1 σ' => ((), σ') ∈ (specRecvSendA σ1.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ1).1)
      (fun i hi hi0 hit hiT hi4 s1 σ1 stk Q Rl J1 hcw hcan X => ?_)
    · refine (RecvPreA.recvFrontA J hcap hcapR core).monoA (fun σ' h => Or.inr ?_)
      obtain ⟨i, σ1, hcan, hh⟩ := h
      exact ⟨σ1, i, hcan, hh⟩
    · obtain ⟨-, xs0, -, hq0, hQ, hB⟩ := J.ep.at_ep hp hk
      have hsdx : sd ∈ xs0 := by
        have : specPtr sd ∈ xs0.map specPtr := by rw [← hq0]; exact List.mem_cons_self
        obtain ⟨y, hy, e⟩ := List.mem_map.1 this
        rwa [specPtr_inj e] at hy
      have hsdT : sd ∈ Z.T := hQ.mem sd hsdx
      have hne_sd : specPtr sd ≠ specPtr i := fun e => hi4 (by rw [← specPtr_inj e]; exact (hB sd hsdx).1)
      obtain ⟨xs, hks, -⟩ := J.ep.tcb sd hsdT
      have hk1 : σ1.kheap (specPtr p) = σ.kheap (specPtr p) := X.epS p hp _ hk
      have hsd1 : σ1.kheap (specPtr sd) = σ.kheap (specPtr sd) := by rw [X.tcb _ xs hne_sd hks, hks]
      have hct1 : σ1.curThread = σ.curThread := by
        have h := congrArg (fun τ : State Unit => τ.curThread) X.fr
        exact h
      have hcur1 : σ1.kheap σ.curThread = σ.kheap σ.curThread := by
        rw [X.tcb _ xc (fun e => hit (specPtr_inj (ct.symm.trans e)).symm) hkc, hkc]
      have tw := X.tw
      have hnk := X.ntfn
      have hbn1 : ∀ y, σ1.kheap σ1.curThread = some (.tcb y) →
          BndOKA N (L.mem s1) σ1 (L.curW s1) y blk := by
        intro y hy
        rw [hct1, hcur1, hkc] at hy
        have hyx : y = xc := KernelObject.tcb.inj (Option.some.inj hy.symm)
        rw [hyx, hcw]
        exact BndOKA.xport (hbn xc hkc) hnk
          X.nsc
          (by rw [scA_eq]; exact tw _ hcT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      have hcov1 := SlotCov.keepA X.osk hcov
      have hsc1 : capA st s1 slot = .Endpoint p badge send true grant grantReply := by
        rw [X.osk.capA hslot]; exact hsc
      have hrsc1 : capA st s1 rslot = .Reply rr rg := by rw [X.osk.capA hrslot]; exact hrsc
      have hsnd1 : ∀ y xt, σ1.kheap (specPtr sd) = some (.tcb y) → σ1.kheap σ1.curThread = some (.tcb xt) →
          y.tcbSchedContext ≠ none ∧ ∀ e' dd,
          y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
            (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) := by
        intro y xt hy hxt
        rw [hsd1] at hy
        rw [hct1, hcur1] at hxt
        exact hsnd y xt hy hxt
      have e1 : L.mem s1 (tTflA sd) = L.mem s (tTflA sd) :=
        tw sd hsdT 3456#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have e2 : L.mem s1 (scA sd) = L.mem s (scA sd) := by
        rw [scA_eq]
        exact tw sd hsdT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have hsndF1 : ∀ y xt, σ1.kheap (specPtr sd) = some (.tcb y) → σ1.kheap σ1.curThread = some (.tcb xt) →
          (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
            ipcBufOfA false y = none ∨
            unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
          (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s1 sd (ipcBufOfA true xt) y f) ∨
          ∃ b, y.tcbFault = some (.timeout b) := by
        intro y xt hy hxt
        rw [hsd1] at hy
        rw [hct1, hcur1] at hxt
        rcases hsndF y xt hy hxt with g | ⟨f, hf, hok⟩ | b
        · exact Or.inl g
        · exact Or.inr (Or.inl ⟨f, hf, Endp.FaultOKA.xport e1 e2 hok⟩)
        · exact Or.inr (Or.inr b)
      have htsc01 : ∀ x y, σ1.kheap σ1.curThread = some (.tcb x) → σ1.kheap (specPtr sd) = some (.tcb y) →
          ¬ (y.tcbFault.elim false isTimeoutFault = true) → x.tcbSchedContext ≠ none := by
        intro x y hx hy hn
        rw [hct1, hcur1] at hx
        rw [hsd1] at hy
        exact htsc0 x y hx hy hn
      exact (RecvPreA.recvPushA_core hA hPl J1 hCs h1 hmb hmax htu hslot hcov1 hsc1 hrslot hrsc1 hrr X.unl hp (by rw [hk1]; exact hk) hbn1 hsnd1 hsndF1 htsc01)

set_option maxHeartbeats 8000000 in
/-- **`recvPushDonA` with the reply possibly still linked to a receive-blocked thread** (the reply may be linked to any thread). -/
theorem RecvPreA.recvPushDonA_repA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply blk rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      y.tcbSchedContext ≠ none ∧ ∀ e' dd,
      y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
        (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
    (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      ∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f)
    (hpas : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)
    (hV : L.mem s (core.num.U64.wrapping_add sd 3664#u64) = 0#u64) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk true σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ).1 ∨
        ∃ σ1, ∃ i : U64, cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (specRecvSendA σ1.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ1).1) := by
  by_cases h0 : L.mem s (Endp.rTcbA rr) = 0#u64
  · exact (J.recvPushDonA hA hPl hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr h0 hp hk hbn hsnd hsndF hpas hV).monoA (fun _ h => Or.inl h)
  · have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    have hcT : L.curW s ∈ Z.T := J.sr.curT
    obtain ⟨xc, hk0, -⟩ := J.ep.tcb (L.curW s) hcT
    have hkc : σ.kheap σ.curThread = some (.tcb xc) := by rw [ct]; exact hk0
    have core := RecvPreA.cancelCoreXA J hA hPl rfl hCs hmb hmax htu (p := p) (badge := badge) (send := send)
      (grant := grant) (grantReply := grantReply) (blk := blk) (rg := rg) hrr h0
      (Out1 := fun σ1 σ' => ((), σ') ∈ (specRecvSendA σ1.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ1).1)
      (fun i hi hi0 hit hiT hi4 s1 σ1 stk Q Rl J1 hcw hcan X => ?_)
    · refine (RecvPreA.recvFrontA J hcap hcapR core).monoA (fun σ' h => Or.inr ?_)
      obtain ⟨i, σ1, hcan, hh⟩ := h
      exact ⟨σ1, i, hcan, hh⟩
    · obtain ⟨-, xs0, -, hq0, hQ, hB⟩ := J.ep.at_ep hp hk
      have hsdx : sd ∈ xs0 := by
        have : specPtr sd ∈ xs0.map specPtr := by rw [← hq0]; exact List.mem_cons_self
        obtain ⟨y, hy, e⟩ := List.mem_map.1 this
        rwa [specPtr_inj e] at hy
      have hsdT : sd ∈ Z.T := hQ.mem sd hsdx
      have hne_sd : specPtr sd ≠ specPtr i := fun e => hi4 (by rw [← specPtr_inj e]; exact (hB sd hsdx).1)
      obtain ⟨xs, hks, -⟩ := J.ep.tcb sd hsdT
      have hk1 : σ1.kheap (specPtr p) = σ.kheap (specPtr p) := X.epS p hp _ hk
      have hsd1 : σ1.kheap (specPtr sd) = σ.kheap (specPtr sd) := by rw [X.tcb _ xs hne_sd hks, hks]
      have hct1 : σ1.curThread = σ.curThread := by
        have h := congrArg (fun τ : State Unit => τ.curThread) X.fr
        exact h
      have hcur1 : σ1.kheap σ.curThread = σ.kheap σ.curThread := by
        rw [X.tcb _ xc (fun e => hit (specPtr_inj (ct.symm.trans e)).symm) hkc, hkc]
      have tw := X.tw
      have hnk := X.ntfn
      have hbn1 : ∀ y, σ1.kheap σ1.curThread = some (.tcb y) →
          BndOKA N (L.mem s1) σ1 (L.curW s1) y blk := by
        intro y hy
        rw [hct1, hcur1, hkc] at hy
        have hyx : y = xc := KernelObject.tcb.inj (Option.some.inj hy.symm)
        rw [hyx, hcw]
        exact BndOKA.xport (hbn xc hkc) hnk
          X.nsc
          (by rw [scA_eq]; exact tw _ hcT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      have hcov1 := SlotCov.keepA X.osk hcov
      have hsc1 : capA st s1 slot = .Endpoint p badge send true grant grantReply := by
        rw [X.osk.capA hslot]; exact hsc
      have hrsc1 : capA st s1 rslot = .Reply rr rg := by rw [X.osk.capA hrslot]; exact hrsc
      have hsnd1 : ∀ y xt, σ1.kheap (specPtr sd) = some (.tcb y) → σ1.kheap σ1.curThread = some (.tcb xt) →
          y.tcbSchedContext ≠ none ∧ ∀ e' dd,
          y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
            (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true) := by
        intro y xt hy hxt
        rw [hsd1] at hy
        rw [hct1, hcur1] at hxt
        exact hsnd y xt hy hxt
      have e1 : L.mem s1 (tTflA sd) = L.mem s (tTflA sd) :=
        tw sd hsdT 3456#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have e2 : L.mem s1 (scA sd) = L.mem s (scA sd) := by
        rw [scA_eq]
        exact tw sd hsdT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      have hsndF1 : ∀ y xt, σ1.kheap (specPtr sd) = some (.tcb y) → σ1.kheap σ1.curThread = some (.tcb xt) →
          (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
            ipcBufOfA false y = none ∨
            unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
          ∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s1 sd (ipcBufOfA true xt) y f := by
        intro y xt hy hxt
        rw [hsd1] at hy
        rw [hct1, hcur1] at hxt
        rcases hsndF y xt hy hxt with g | ⟨f, hf, hok⟩
        · exact Or.inl g
        · exact Or.inr ⟨f, hf, Endp.FaultOKA.xport e1 e2 hok⟩
      have hpas1 : ∀ y, σ1.kheap σ1.curThread = some (.tcb y) → y.tcbSchedContext = none := by
        intro y hy
        rw [hct1, hcur1] at hy
        exact hpas y hy
      have hV1 : L.mem s1 (core.num.U64.wrapping_add sd 3664#u64) = 0#u64 := by
        rw [tw sd hsdT 3664#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
        exact hV
      exact (RecvPreA.recvPushDonA_core hA hPl J1 hCs h1 hmb hmax htu hslot hcov1 hsc1 hrslot hrsc1 hrr X.unl hp (by rw [hk1]; exact hk) hbn1 hsnd1 hsndF1 hpas1 hV1)

set_option maxHeartbeats 4000000 in
/-- **`RecvPreA.recvBlockRAnyA_repA` at a syscall entry.** -/
theorem JSyscallA.recvBlockRAnyA_repA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true true σ
      (fun σ' => RAnyOutA p rr x σ σ' ∨
        ∃ σ1, ∃ i : U64, cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
          ∃ x1, σ1.kheap (specPtr p) = some (.endpoint x1) ∧ RAnyOutA p rr x1 σ1 σ') :=
  RecvPreA.recvBlockRAnyA_repA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr hp
    hk hcb hbn

set_option maxHeartbeats 4000000 in
/-- **`RecvPreA.recvPushA_repA` at a syscall entry.** -/
theorem JSyscallA.recvPushA_repA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply blk rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      y.tcbSchedContext ≠ none ∧ ∀ e' dd,
      y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
        (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
    (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      (∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f) ∨
      ∃ b, y.tcbFault = some (.timeout b)) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk true σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ).1 ∨
        ∃ σ1, ∃ i : U64, cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (specRecvSendA σ1.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ1).1) :=
  RecvPreA.recvPushA_repA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr hp
    hk hbn hsnd hsndF
    (fun x _ hx _ _ => by obtain ⟨y, hy, e, -⟩ := J.curInv.tcb; rw [hx] at hy; cases hy; rw [e]; exact Option.some_ne_none _)

set_option maxHeartbeats 4000000 in
/-- **`RecvPreA.recvPushDonA_repA` at a syscall entry.** -/
theorem JSyscallA.recvPushDonA_repA
    (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hCs : ∀ c ∈ Z.Cs, c.val < fl4A64Platform.numNodes) (h1 : fl4A64Platform.numNodes = 1)
    (hmb : ∀ a, sporadic.min_budget ar a ⦃ mb => mb.bv = MIN_BUDGET ⦄)
    (hmax : maxTicksToUs = core.num.U64.MAX.bv)
    (htu : ∀ a v, ar.ticks_to_us a v ⦃ r => r.bv = ticksToUs v.bv ⦄)
    {p badge slot rr rslot : U64} {send grant grantReply blk rg : Bool}
    (hcap : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.CAP)) =
      ok (.Ok (.Endpoint p badge send true grant grantReply)))
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot)
    (hsc : capA st s slot = .Endpoint p badge send true grant grantReply)
    (hcapR : cspace.lookup_cap st s (L.curW s) (L.mem s (regWA (L.curW s) layout.reg.REPLY)) = ok (.Ok (.Reply rr rg)))
    (hrslot : rslot ∈ OS) (hrsc : capA st s rslot = .Reply rr rg) (hrr : rr ∈ Rp)
    (hp : p ∈ E) {sd : U64} {q : List ObjRef}
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q))))
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y blk)
    (hsnd : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      y.tcbSchedContext ≠ none ∧ ∀ e' dd,
      y.tcbState = .blockedOnSend e' dd → (dd.senderIsCall = true ∨ y.tcbFault ≠ none) ∧
        (dd.senderCanGrant = true ∨ dd.senderCanGrantReply = true))
    (hsndF : ∀ y xt, σ.kheap (specPtr sd) = some (.tcb y) → σ.kheap σ.curThread = some (.tcb xt) →
      (y.tcbFault = none ∧ ∀ e' dd, y.tcbState = .blockedOnSend e' dd → dd.senderCanGrant = false ∨
        ipcBufOfA false y = none ∨
        unat (dataToMessageInfo (y.tcbArch.tcbContext.userRegs msg_info_register)).miExtraCaps = 0) ∨
      ∃ f, y.tcbFault = some f ∧ Endp.FaultOKA (L := L) s sd (ipcBufOfA true xt) y f)
    (hpas : ∀ y, σ.kheap σ.curThread = some (.tcb y) → y.tcbSchedContext = none)
    (hV : L.mem s (core.num.U64.wrapping_add sd 3664#u64) = 0#u64) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m blk true σ
      (fun σ' => ((), σ') ∈ (specRecvSendA σ.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ).1 ∨
        ∃ σ1, ∃ i : U64, cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
          ((), σ') ∈ (specRecvSendA σ1.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ1).1) :=
  RecvPreA.recvPushDonA_repA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr hp
    hk hbn hsnd hsndF hpas hV

end

end

end Fl4ProofsA64.P3
