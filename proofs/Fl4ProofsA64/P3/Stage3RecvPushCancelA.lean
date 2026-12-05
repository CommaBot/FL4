/-
P3 (aarch64, A64-P3 Stage 3, e5b): **the push arms (`recvPushA`, `recvPushDonA`) with the reply object possibly still linked
to a receive-blocked thread** (`hunl` weakened to `RepSelA`).

The cancel of `take_reply` is the frozen footprint `CancelFootA`; the arms' facts are carried to the state after the
cancel with it, without any footprint of their own:
* `RecvPreA.pushXportA`: the endpoint, the sender and the current thread keep their heap objects, the TCB words
  (`wa u K`, `K` off state / `Ep` links / fault: `tTflA`, `scA`, the VCPU word) and the notification words are kept.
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

/-- **What the push arms need after the cancel** (module docstring). -/
theorem RecvPreA.pushXportA
    (J : RecvPreA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {rr i : U64} (hrr : rr ∈ Rp) (hiT : i ∈ Z.T) (hit : i ≠ L.curW s) {xi : Tcb}
    (hki : σ.kheap (specPtr i) = some (.tcb xi)) {e' : ObjRef} {d : ReceiverPayload}
    (hs : xi.tcbState = .blockedOnReceive e' (some (specPtr rr)) d)
    {s1 : S} {σ1 : State Unit} (hfr : σ1 = { σ with kheap := σ1.kheap })
    (hoth : ∀ q, q ≠ specPtr i → (∀ z, σ.kheap q ≠ some (.endpoint z)) → (∀ y, σ.kheap q ≠ some (.reply y)) →
      σ1.kheap q = σ.kheap q)
    (hqo : ∀ q, q ≠ e' → q ≠ specPtr rr → q ≠ specPtr i → σ1.kheap q = σ.kheap q)
    (hft : WritesIn st s s1 (CancelFootA st Rp Z.T s i))
    {p sd : U64} {q : List ObjRef} (hp : p ∈ E)
    (hk : σ.kheap (specPtr p) = some (.endpoint (.sendEP (specPtr sd :: q)))) :
    sd ∈ Z.T ∧ σ1.kheap (specPtr p) = σ.kheap (specPtr p) ∧ σ1.kheap (specPtr sd) = σ.kheap (specPtr sd) ∧
    σ1.curThread = σ.curThread ∧ σ1.kheap σ.curThread = σ.kheap σ.curThread ∧
    (∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3496 → K.val ≠ 3504 →
      K.val ≠ 3376 → L.mem s1 (wa u K) = L.mem s (wa u K)) ∧
    (∀ q ∈ N, ∀ K : U64, K.val < 40 → K.val % 8 = 0 → L.mem s1 (wa q K) = L.mem s (wa q K)) ∧
    (∀ q ∈ N, σ1.kheap (specPtr q) = σ.kheap (specPtr q)) := by
  have JB := JStage3A.toBA J.toJStage3A
  have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
  obtain ⟨heE, z, hkz, hq⟩ := J.blkQ.ep i hiT xi hki e' (by rw [hs]; rfl)
  obtain ⟨xr, hkr, -⟩ := J.ep.reply rr hrr
  obtain ⟨hst1, xs0, -, hq0, hQ, hB⟩ := J.ep.at_ep hp hk
  have hsdx : sd ∈ xs0 := by
    have : specPtr sd ∈ xs0.map specPtr := by rw [← hq0]; exact List.mem_cons_self
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    rwa [specPtr_inj e] at hy
  have hsdT : sd ∈ Z.T := hQ.mem sd hsdx
  have hs4 : (L.mem s (stA sd)).val = 4 := (hB sd hsdx).1
  have hxi := J.ep.at_tcb hiT hki
  have hi3 : (L.mem s (stA i)).val = 3 := by rw [hxi.st, hs]; rfl
  have hne_sd : sd ≠ i := fun e => by rw [e] at hs4; omega
  have hpe : specPtr p ≠ e' := by
    intro e
    rw [← e, hk] at hkz
    obtain rfl := KernelObject.endpoint.inj (Option.some.inj hkz)
    have hmem : specPtr i ∈ specPtr sd :: q := hq
    rw [hq0] at hmem
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 hmem
    have := (hB y hy).1
    rw [specPtr_inj ey, hi3] at this
    omega
  have hpr : specPtr p ≠ specPtr rr := fun e => by rw [e, hkr] at hk; cases hk
  have hpi : specPtr p ≠ specPtr i := fun e => by rw [e, hki] at hk; cases hk
  obtain ⟨xs, hks, -⟩ := J.ep.tcb sd hsdT
  obtain ⟨xc, hk0, -⟩ := J.ep.tcb (L.curW s) J.sr.curT
  have hsdi : specPtr sd ≠ specPtr i := fun e => hne_sd (specPtr_inj e)
  have hci : specPtr (L.curW s) ≠ specPtr i := fun e => hit (specPtr_inj e).symm
  have tw : ∀ u ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 → K.val ≠ 3328 → K.val ≠ 3496 → K.val ≠ 3504 →
      K.val ≠ 3376 → L.mem s1 (wa u K) = L.mem s (wa u K) := fun u hu K h1 h2 h3 h4 h5 h6 =>
    hft.mem_eq (field_aligned (J.sr.core.tcbs u hu) h1 h2) (JB.cancelFoot_tcbOffA heE hiT hu h1 ⟨h3, h4, h5⟩ h6)
  refine ⟨hsdT, hqo _ hpe hpr hpi, ?_, ?_, ?_, tw, ?_, ?_⟩
  · exact hoth _ hsdi (fun z c => by rw [hks] at c; cases c) (fun y c => by rw [hks] at c; cases c)
  · have h := congrArg (fun τ : State Unit => τ.curThread) hfr
    exact h
  · rw [ct]
    exact hoth _ hci (fun z c => by rw [hk0] at c; cases c) (fun y c => by rw [hk0] at c; cases c)
  · intro q hq K h1 h2
    have hna := J.iplaced.n.ntfn q hq
    have hv : (wa q K).val = q.val + K.val := Notif.nfield_val hna (by omega)
    exact hft.mem_eq (Notif.nfield_aligned hna (by omega) h2)
      (JB.cancelFoot_ntfnOffA heE hiT hq (by omega) (by omega))
  · intro q hq
    obtain ⟨x0, hkn0, -⟩ := J.ntfn.ntfn q hq
    exact hoth _ (fun e => by rw [e, hki] at hkn0; cases hkn0) (fun z c => by rw [hkn0] at c; cases c)
      (fun y c => by rw [hkn0] at c; cases c)

set_option maxHeartbeats 8000000 in
/-- **`recvPushA` with the reply possibly still linked to a receive-blocked thread** (`hunl` weakened to `RepSelA`). -/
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
    (hrep : RepSelA st Z.T s σ (L.curW s) rr)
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
  rcases hrep with h0 | ⟨i, hi, hi0, hit, hiT, xi, e', d, hki, hs⟩
  · exact (J.recvPushA hA hPl hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr h0 hp hk hbn hsnd hsndF htsc0).monoA (fun _ h => Or.inl h)
  · have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    have hcT : L.curW s ∈ Z.T := J.sr.curT
    obtain ⟨xc, hk0, -⟩ := J.ep.tcb (L.curW s) hcT
    have hkc : σ.kheap σ.curThread = some (.tcb xc) := by rw [ct]; exact hk0
    have core := RecvPreA.cancelCoreA J hA hPl rfl hCs hmb hmax htu (p := p) (badge := badge) (send := send)
      (grant := grant) (grantReply := grantReply) (blk := blk) (rg := rg) hrr hi hi0 hit hiT hki hs
      (Out1 := fun σ1 σ' => ((), σ') ∈ (specRecvSendA σ1.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ1).1)
      (fun s1 σ1 Q Rl J1 hcw hcan hfr hoth hunl1 osk z0 hz0 hz1 hqo hft => ?_)
    · refine (RecvPreA.recvFrontA J hcap hcapR core).monoA (fun σ' h => Or.inr ?_)
      obtain ⟨σ1, hcan, hh⟩ := h
      exact ⟨σ1, i, hcan, hh⟩
    · obtain ⟨hsdT, hk1, hsd1, hct1, hcur1, tw, nw, hnk⟩ := J.pushXportA hrr hiT hit hki hs hfr hoth hqo hft hp hk
      have hbn1 : ∀ y, σ1.kheap σ1.curThread = some (.tcb y) →
          BndOKA N (L.mem s1) σ1 (L.curW s1) y blk := by
        intro y hy
        rw [hct1, hcur1, hkc] at hy
        have hyx : y = xc := KernelObject.tcb.inj (Option.some.inj hy.symm)
        rw [hyx, hcw]
        exact BndOKA.xport (hbn xc hkc) hnk
          (fun nn hn => by rw [Notif.nScA_eq]; exact nw nn hn _ (by simp) (by simp))
          (by rw [scA_eq]; exact tw _ hcT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      have hcov1 := SlotCov.keepA osk hcov
      have hsc1 : capA st s1 slot = .Endpoint p badge send true grant grantReply := by
        rw [osk.capA hslot]; exact hsc
      have hrsc1 : capA st s1 rslot = .Reply rr rg := by rw [osk.capA hrslot]; exact hrsc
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
      exact (RecvPreA.recvPushA_core hA hPl J1 hCs h1 hmb hmax htu hslot hcov1 hsc1 hrslot hrsc1 hrr hunl1 hp (by rw [hk1]; exact hk) hbn1 hsnd1 hsndF1 htsc01)

set_option maxHeartbeats 8000000 in
/-- **`recvPushDonA` with the reply possibly still linked to a receive-blocked thread** (`hunl` weakened to `RepSelA`). -/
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
    (hrep : RepSelA st Z.T s σ (L.curW s) rr)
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
  rcases hrep with h0 | ⟨i, hi, hi0, hit, hiT, xi, e', d, hki, hs⟩
  · exact (J.recvPushDonA hA hPl hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr h0 hp hk hbn hsnd hsndF hpas hV).monoA (fun _ h => Or.inl h)
  · have ct : σ.curThread = specPtr (L.curW s) := J.j.1.sch.curThread
    have hcT : L.curW s ∈ Z.T := J.sr.curT
    obtain ⟨xc, hk0, -⟩ := J.ep.tcb (L.curW s) hcT
    have hkc : σ.kheap σ.curThread = some (.tcb xc) := by rw [ct]; exact hk0
    have core := RecvPreA.cancelCoreA J hA hPl rfl hCs hmb hmax htu (p := p) (badge := badge) (send := send)
      (grant := grant) (grantReply := grantReply) (blk := blk) (rg := rg) hrr hi hi0 hit hiT hki hs
      (Out1 := fun σ1 σ' => ((), σ') ∈ (specRecvSendA σ1.curThread (specPtr p) (some (specPtr rr)) (specPtr sd :: q) σ1).1)
      (fun s1 σ1 Q Rl J1 hcw hcan hfr hoth hunl1 osk z0 hz0 hz1 hqo hft => ?_)
    · refine (RecvPreA.recvFrontA J hcap hcapR core).monoA (fun σ' h => Or.inr ?_)
      obtain ⟨σ1, hcan, hh⟩ := h
      exact ⟨σ1, i, hcan, hh⟩
    · obtain ⟨hsdT, hk1, hsd1, hct1, hcur1, tw, nw, hnk⟩ := J.pushXportA hrr hiT hit hki hs hfr hoth hqo hft hp hk
      have hbn1 : ∀ y, σ1.kheap σ1.curThread = some (.tcb y) →
          BndOKA N (L.mem s1) σ1 (L.curW s1) y blk := by
        intro y hy
        rw [hct1, hcur1, hkc] at hy
        have hyx : y = xc := KernelObject.tcb.inj (Option.some.inj hy.symm)
        rw [hyx, hcw]
        exact BndOKA.xport (hbn xc hkc) hnk
          (fun nn hn => by rw [Notif.nScA_eq]; exact nw nn hn _ (by simp) (by simp))
          (by rw [scA_eq]; exact tw _ hcT 3464#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
      have hcov1 := SlotCov.keepA osk hcov
      have hsc1 : capA st s1 slot = .Endpoint p badge send true grant grantReply := by
        rw [osk.capA hslot]; exact hsc
      have hrsc1 : capA st s1 rslot = .Reply rr rg := by rw [osk.capA hrslot]; exact hrsc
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
      exact (RecvPreA.recvPushDonA_core hA hPl J1 hCs h1 hmb hmax htu hslot hcov1 hsc1 hrslot hrsc1 hrr hunl1 hp (by rw [hk1]; exact hk) hbn1 hsnd1 hsndF1 hpas1 hV1)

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
    (hrep : RepSelA st Z.T s σ (L.curW s) rr)
    (hp : p ∈ E) {x : Endpoint} (hk : σ.kheap (specPtr p) = some (.endpoint x)) (hcb : CanBlockA true x)
    (hbn : ∀ y, σ.kheap σ.curThread = some (.tcb y) → BndOKA N (L.mem s) σ (L.curW s) y false) :
    HRecvPostA st AR ar hPl.ipa n Z.Cs s a m true true σ
      (fun σ' => RAnyOutA p rr x σ σ' ∨
        ∃ σ1, ∃ i : U64, cancelIpc (Z := Unit) (specPtr i) σ = ({((), σ1)}, False) ∧
          ∃ x1, σ1.kheap (specPtr p) = some (.endpoint x1) ∧ RAnyOutA p rr x1 σ1 σ') :=
  RecvPreA.recvBlockRAnyA_repA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr hrep hp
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
    (hrep : RepSelA st Z.T s σ (L.curW s) rr)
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
  RecvPreA.recvPushA_repA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr hrep hp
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
    (hrep : RepSelA st Z.T s σ (L.curW s) rr)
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
  RecvPreA.recvPushDonA_repA hA hPl J.toRecvPreA hCs h1 hmb hmax htu hcap hslot hcov hsc hcapR hrslot hrsc hrr hrep hp
    hk hbn hsnd hsndF hpas hV

end

end

end Fl4ProofsA64.P3
