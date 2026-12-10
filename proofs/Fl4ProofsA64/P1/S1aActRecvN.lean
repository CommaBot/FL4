import Fl4ProofsA64.P1.S1aActRecvEnt

/-!
P1 (aarch64, A64-P1 Wave-28 slot 4, Phase 2): **the arm-restricted `Recv` entry, with no `[S]`** (`recv.entBN`).

* **`syscall.handle_recv.schedActN`**: `handle_recv.schedAct` with its two `[S]` replaced by per-run *arm conditions*: the
  looked-up cap is a receive endpoint cap or a receive notification cap (`RecvArm`), the reply cap (when `rep`) is a Reply cap,
  a bound notification is bound to the caller, and **the endpoint has no waiting sender** at every `RecvPre` state
  (`epState ∈ {0, 2}`). So `cap_fault_recv` and `receive_from_sender` are unreachable and need no hook.
* **`syscall.handle_recv.armP`** (W29): the dispatch walk on the receive arms for any post; `schedActN` is its `SchedAct` corollary
  and `handle_recv.rvi` (`S1aActRecvC`) its `RunVcpuInv` one.
* **`syscall.syscall.recv.entBN`**: `recv.entA` over `handle_recv.schedActN`; the per-run premise is `recv.entN`'s plus the arm conditions.

Premises: [P] `P0.ArchTotal`; [J] `RunVcpuInv`; arm conditions (named, per run). No `[S]`. Covers neither a waiting sender nor a fault;
`recv.entA` (with `RecvS`) covers those, with the two `[S]` that `XferOK` (absent from the S1a chain) forces.
-/

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1
open fl4_core_a64 Fl4ProofsA64.P0.Consts

section
variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {T : Set U64} {Ω : Set U64} {H : Heap}
variable {Cs Sg Rp Scs Nt Ac : Set U64} {Z : U64 → Nat}

/-- A receive arm of `handle_recv`: a receive endpoint cap or a receive notification cap. -/
def RecvArm (c : capability.Cap) : Prop :=
  (∃ p b x z w, c = .Endpoint p b x true z w) ∨ (∃ p b x, c = .Notification p b x true)

/-- **`handle_recv` on the receive arms**, for any post: `receive_ipc` (`hRI`) and `receive_signal` (`hRS`) are its only exits
(`RecvArm` cap, Reply cap, bound notification bound to the caller). `E` carries a fact of the looked-up endpoint to `RI`. -/
theorem syscall.handle_recv.armP {A : Type _} {ar : machine.Arch A} (s : S) (a : A) (blk rep : Bool)
    (hlk : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ c, r = .Ok c → CapTyped H Rp Nt c ⦄)
    (hArm : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ c, r = .Ok c ∧ RecvArm c ⦄)
    (hRep : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ q g, r = .Ok (.Reply q g) ⦄)
    (hbd : ∀ p, obj.Ntfn.bound_tcb st p s ⦃ bd => bd = 0#u64 ∨ bd = L.curW s ⦄) (Post : S → Prop) (E : U64 → Prop)
    (hE : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ p b x rcv z w, r = .Ok (.Endpoint p b x rcv z w) → E p ⦄)
    (RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep → E e →
      (∀ p g, rc = .Reply p g → p ∈ Rp) → endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => Post s' ⦄)
    (RS : ∀ n, n ∈ Nt → H n = some .ntfn → notification.receive_signal st ar s a (L.curW s) n blk ⦃ s' _ => Post s' ⦄) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => Post s' ⦄ := by
  unfold syscall.handle_recv
  step with sched.cur_thread.spec as ⟨t, et⟩
  have et' : t = L.curW s := et
  subst et'
  step with obj.Tcb.reg.spec as ⟨cptr⟩
  refine WP.spec_bind (WP.spec_and (WP.spec_and (hlk cptr) (hArm cptr)) (hE cptr)) fun r hh0 => ?_
  obtain ⟨hh, hEr⟩ := hh0
  split
  · rename_i c
    obtain ⟨hr, hg⟩ := hh
    have hct := hr c rfl
    obtain ⟨c', e', hg'⟩ := hg
    cases e'
    split
    all_goals first | (exfalso; rcases hg' with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, e⟩ <;> cases e; done) | skip
    · rename_i p b x rcv z w
      have hpH := hct.1 p b x rcv z w rfl
      rcases hg' with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, e⟩
      swap
      · cases e
      cases e
      split
      · split
        · step with obj.Tcb.reg.spec as ⟨rptr⟩
          refine WP.spec_bind (WP.spec_and (hlk rptr) (hRep rptr)) fun r1 hh1 => ?_
          split
          · rename_i c1
            obtain ⟨hr1, hg1⟩ := hh1
            have hct1 := hr1 c1 rfl
            obtain ⟨q, g, e1⟩ := hg1
            cases e1
            split
            all_goals first | (exfalso; contradiction; done) | skip
            exact RI (capability.Cap.Endpoint p b x _ z w) _ p rfl hpH (hEr p b x _ z w rfl) (fun q g e => hct1.2.2 q g e)
          · exfalso; obtain ⟨-, q, g, e1⟩ := hh1; cases e1
        · exact RI (capability.Cap.Endpoint p b x _ z w) _ p rfl hpH (hEr p b x _ z w rfl) (fun q g e => by cases e)
      · exfalso; contradiction
    · rename_i p b x rcv
      obtain ⟨hpN, hpH⟩ := hct.2.1 p b x rcv rfl
      rcases hg' with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, e⟩
      · cases e
      cases e
      refine WP.spec_bind (WP.spec_and (obj.Ntfn.bound_tcb.val s p) (hbd p)) fun bd hbb => ?_
      obtain ⟨_, hbd'⟩ := hbb
      split
      · split
        · split
          · exfalso
            rename_i hn0 hn1
            simp only [bne_iff_ne, ne_eq] at hn0 hn1
            rcases hbd' with e | e
            · exact hn0 e
            · exact hn1 e
          · exact RS p hpN hpH
        · exact RS p hpN hpH
      · exfalso; contradiction
  · exfalso; obtain ⟨-, c, e, -⟩ := hh; cases e


theorem syscall.handle_recv.schedActN {A : Type _} {ar : machine.Arch A} (hA : P0.ArchTotal ar)
    (hNt : ∀ n ∈ Nt, H n = some .ntfn) (s : S) (a : A) (blk rep : Bool)
    (h : BlkOK st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hs : SchedAct st s) (hc : CanBlock st T Ac s (L.curW s))
    (hlk : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∀ c, r = .Ok c → CapTyped H Rp Nt c ⦄)
    (h3 : ∀ n ∈ Nt, L.epState s n ≠ 3#u64) (hRV : RunVcpuInv st T s)
    (hvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (hArm : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ c, r = .Ok c ∧ RecvArm c ⦄)
    (hRep : ∀ cptr, cspace.lookup_cap st s (L.curW s) cptr ⦃ r => ∃ q g, r = .Ok (.Reply q g) ⦄)
    (hbd : ∀ p, obj.Ntfn.bound_tcb st p s ⦃ bd => bd = 0#u64 ∨ bd = L.curW s ⦄)
    (hIdle : ∀ (rc : capability.Cap) (e : U64), (∀ p g, rc = .Reply p g → p ∈ Rp) → H e = some .ep →
      ∀ s2 : S, RecvPre st ar s a (L.curW s) rc s2 → L.epState s2 e = 0#u64 ∨ L.epState s2 e = 2#u64) :
    syscall.handle_recv st ar s a blk rep ⦃ s' _ => SchedAct st s' ⦄ := by
  obtain ⟨⟨Q, R, h0⟩, hB, hX, hS, hSg⟩ := h
  have RI : ∀ (c rc : capability.Cap) (e : U64), capability.Cap.ptr c = ok e → H e = some .ep →
      (∀ p g, rc = .Reply p g → p ∈ Rp) →
      endpoint.receive_ipc st ar s a (L.curW s) c blk rc ⦃ s' _ => SchedAct st s' ⦄ := fun c rc e hp hH hr =>
    WP.spec_mono (endpoint.receive_ipc.schedAct hA s a _ c blk rc e Q R h0 hB hX hS hSg hc hp hH hr hNt hRV hvm hs
      (fun s2 a2 r _ _ _ _ _ h0' h2' hp2 _ => absurd (hIdle rc e hr hH s2 hp2) (by
        rintro (e0 | e0)
        · exact h0' e0
        · exact h2' e0))) fun r h => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact h.2
  have RS : ∀ n, n ∈ Nt → H n = some .ntfn → notification.receive_signal st ar s a (L.curW s) n blk ⦃ s' _ =>
      SchedAct st s' ⦄ := fun n hn hH =>
    WP.spec_mono (notification.receive_signal.schedAct hA s a _ n blk Q R h0 hB hX hS hSg hc hn hH (h3 n hn)
      (hRV.zero hc.mem hvm) hs) fun r h => by
        obtain ⟨s', a'⟩ := r
        simp only [WP.uncurry'_pair] at h ⊢
        exact h.2
  exact syscall.handle_recv.armP s a blk rep hlk hArm hRep hbd _ (fun _ => True)
    (fun cptr => WP.spec_mono (hlk cptr) fun _ _ _ _ _ _ _ _ _ => trivial) (fun c rc e hp hH _ => RI c rc e hp hH) RS

end

end Fl4ProofsA64.P1
