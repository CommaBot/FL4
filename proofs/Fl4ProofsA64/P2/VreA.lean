/-
# P2 (AArch64 vm timer, line P2-A64VT gen 1): `arm_vm_entry_ready`'s obligations under rules 7 and 8

`localvm.arm_vm_entry_ready s n` (fl4-sync's `local_arm_vm_entry`: the check `exit` makes before an `ARMVCPURun`
caller's guest runs, holding the lock of the bound notification `n`) reads the current thread `ct`, its `STATE`,
`RUN_VCPU` and `BOUND_NTFN`, and, when `ct`'s `BOUND_NTFN` is `n ≠ 0`, `n`'s `TAIL_STATE`; it writes nothing (no
x86_64 counterpart: x86_64's `vm_entry_ready` has no P2 path). As a local path body it returns its answer with the
state and the Arch value unchanged (`vreBody`), every run accepted (it writes nothing, so a "decline" would be the
same run):

* `localvm.arm_vm_entry_ready.guard`: on any store answering those five words as `st`, the answer is `st`'s;
* `VrePre`: the shared `ARMVCPURun` entry facts `VBase` (`P2/VexitAPre.lean`) and **[J] `ntw`** (x86_64
  `VexitEnt.ntw`, the VM-timer path's premise: every notification's 64 bytes are words of its region);
* `VrePre.rdCur` / `rdSt` / `rdRv` / `rdBn` / `rdNq`: the five words are `VxRS` words (`ct`'s `STATE` / `RUN_VCPU`
  home words, `BOUND_NTFN` the gate's, `n`'s `TAIL_STATE` its bound thread's home core: rule 4);
* `vre_altR`: at an alternative state of an entry state (`Alt` for `VxRS`) the same five words are read, all
  `VxRS` words of the entry;
* **`vre_pathObl`**, **`vre_pathSide`** (`RS = VxRS`, `WS = DS = ∅`, `Acc = True`).

Premises: `VrePre`'s (`VBase`'s, see `P2/VexitAPre.lean`; `ntw` [J]); `vre_pathSide`: `VxLay` [J] (for
`ko_aligned`), [J] `hEU` (`VrePre` survives an aligned user write, as x86_64 `vtimer_localPath`'s `hEU`), [P] `hlk`
(locks survive it), `RegionOKV` / `UserOKV` [J].
-/
import Fl4ProofsA64.P2.VrunAWalk
import Fl4ProofsA64.P2.VexitAPre
import Fl4ProofsA64.P2.VcpuLayJ
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P0.Consts
open Fl4ProofsA64.P2.OwnMap (KLayout own region fld GateField TimerField GField tcbOwner ntfnOwner)
open Fl4ProofsA64.P2.OwnMapV (KLayoutV ownV RegionOKV UserOKV Special)

noncomputable section

/-- **`arm_vm_entry_ready` as a local path body**: the answer, the state and the Arch value unchanged. -/
def vreBody (S : Type) (n : U64) : ∀ {A : Type}, machine.Arch A → machine.Store S → S → A → Result (Bool × S × A) :=
  fun _ m s a => do
    let b ← localvm.arm_vm_entry_ready m s n
    ok (b, s, a)

section guard
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {R : U64 → Prop}
variable {gS : machine.Store S} [GRd gS st R]

/-- **`arm_vm_entry_ready` on a store answering its five words as `st`** (module docstring). -/
theorem localvm.arm_vm_entry_ready.guard (x : S) (n : U64)
    (h1 : R (L.nodeAt x (L.cpu x) layout.node.CUR_THREAD)) (h2 : R (stA (L.curW x)))
    (h3 : R (runVcpuA (L.curW x))) (h4 : R (boundA (L.curW x)))
    (h5 : L.mem x (boundA (L.curW x)) = n → n ≠ 0#u64 → R (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE)) :
    localvm.arm_vm_entry_ready gS x n = localvm.arm_vm_entry_ready st x n := by
  unfold localvm.arm_vm_entry_ready
  rw [sched.cur_thread.guard x h1, cur_thread_ok]
  simp only [bind_ok]
  rw [obj.Tcb.state.guard _ x h2, localvm.run_vcpu.guard x _ h3, obj.Tcb.bound_ntfn.guard _ x h4,
    eq_of_spec_fd (obj.Tcb.bound_ntfn.val (L := L) x _)]
  simp only [bind_ok]
  by_cases cb : L.mem x (boundA (L.curW x)) = n
  · subst cb
    rw [localvm.ntfn_quiet.guard x _ (h5 rfl)]
  · simp only [if_neg cb]

end guard

section pre
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

variable (st) in
/-- **`arm_vm_entry_ready`'s entry facts** (module docstring). -/
structure VrePre (K : KLayoutV) (T Cs Ω : Set U64) (H : Heap) (Sg Rp Scs Nt : Set U64) (Z : U64 → Nat)
    (Ac : Set U64) (s : S) : Prop extends VBase st K T Cs Ω H Sg Rp Scs Nt Z Ac s where
  /-- [J] (x86_64 `VexitEnt.ntw`) a notification's 64 bytes are words of its region (P1's typed heap). -/
  ntw : ∀ p ∈ Nt, ∀ k : U64, k.val < 64 → region K.toKLayout (core.num.U64.wrapping_add p k) = .ntfn p

variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop} {s : S}

section rd
variable (hK : RegionOKV K) (P : VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
include hK P

theorem VrePre.rdCur : VxRS (st := st) K Locks s (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD) :=
  P.toVBase.rdNode hK _ (by rw [curth_val]; omega) (by rw [curth_val])

theorem VrePre.rdSt : VxRS (st := st) K Locks s (stA (L.curW s)) := by
  rw [stA_eq]
  exact P.toVBase.rdHome hK (off := 3328#u64) (P.hT _ P.toVBase.cT) P.curAff (by simp) (by simp) (by simp)
    (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])

theorem VrePre.rdRv : VxRS (st := st) K Locks s (runVcpuA (L.curW s)) :=
  P.toVBase.rdHome hK (off := 3672#u64) (P.hT _ P.toVBase.cT) P.curAff (by simp) (by simp) (by simp)
    (by simp [GateField]) (by simp [TimerField]) (by simp [GField]) (by simp [OwnMapV.FpOff])

theorem VrePre.rdBn : VxRS (st := st) K Locks s (boundA (L.curW s)) :=
  P.toVBase.rdGate hK (off := 3368#u64) (P.hT _ P.toVBase.cT) (by simp) (by simp) (by simp) (by simp [GateField])

/-- The bound notification's `TAIL_STATE` (x86_64 `ntfn_tail_rd`'s proof, for `VxRS`). -/
theorem VrePre.rdNq {n : U64} (hb : L.mem s (boundA (L.curW s)) = n) (hn : n ≠ 0#u64) :
    VxRS (st := st) K Locks s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE) := by
  subst hb
  have B := P.toVBase
  have hI := P.bxi
  have hcT : L.curW s ∈ T := B.cT
  have hNt := hI.2.2.1.2.2.bnd _ hcT hn
  have hbt := hI.2.2.1.2.2.bs.tb _ hcT hn
  obtain ⟨p1, p2⟩ := hI.2.2.1.1.ntP _ hNt
  have hv : layout.ntfn.TAIL_STATE.val = 8 := by simp [layout.ntfn.TAIL_STATE]
  have hr := P.ntw _ hNt _ (by rw [hv]; omega)
  refine B.rdOwn hK (by unfold Aligned; rw [ntfn_word_val p1 p2 (by rw [hv]; omega)]; omega)
    (B.notUser hK (by rw [hr]; simp)) (B.nsp hK (by rw [hr]; simp) (fun t e => by rw [hr] at e; cases e))
    (Or.inl ?_)
  show HeldBy (L.cpu s) (Locks s) (own K.toKLayout (L.mem s) _)
  have e : own K.toKLayout (L.mem s) (core.num.U64.wrapping_add (L.mem s (boundA (L.curW s)))
      layout.ntfn.TAIL_STATE) =
      ntfnOwner K.toKLayout (L.mem s) (L.mem s (boundA (L.curW s))) layout.ntfn.TAIL_STATE.val := by
    simp only [own, hr]
    rw [ntfn_word_val p1 p2 (by rw [hv]; omega), Nat.add_sub_cancel_left]
  have eB : L.mem s (fld (L.mem s (boundA (L.curW s))) 24#u64) = L.curW s := by
    have eA : fld (L.mem s (boundA (L.curW s))) 24#u64 = ntfnBtA (L.mem s (boundA (L.curW s))) := by
      unfold fld ntfnBtA layout.ntfn.BOUND_TCB
      rfl
    rw [eA]; exact hbt
  rw [e, hv, ntfnOwner, if_neg (by omega), eB, if_pos (P.hT _ hcT)]
  exact P.curAff

end rd

variable {cls : U64 → U64 → U64} {ko : U64 → Fl4Proofs.P2.Serial.ClsOwner U64} {User : U64 → Prop}

/-- **At an alternative state of an entry state the same five words are read**, all `VxRS` words of the entry
(module docstring). -/
theorem vre_altR (hK : RegionOKV K) (P : VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac s) {s' : S}
    (Al : Alt st (VxRS (st := st) K Locks s) cls ko User s s') (n : U64) :
    VxRS (st := st) K Locks s (L.nodeAt s' (L.cpu s') layout.node.CUR_THREAD) ∧
      VxRS (st := st) K Locks s (stA (L.curW s')) ∧ VxRS (st := st) K Locks s (runVcpuA (L.curW s')) ∧
      VxRS (st := st) K Locks s (boundA (L.curW s')) ∧
      (L.mem s' (boundA (L.curW s')) = n → n ≠ 0#u64 →
        VxRS (st := st) K Locks s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE)) := by
  have e0 : L.nodeAt s' (L.cpu s') layout.node.CUR_THREAD = L.nodeAt s (L.cpu s) layout.node.CUR_THREAD := by
    rw [Al.cpu, nodeAt_of_ksb Al.ksb]
  have rc := P.rdCur (Locks := Locks) hK
  have ec : L.curW s' = L.curW s := by
    unfold LawfulStore.curW
    rw [e0]
    exact Al.read _ rc
  have rb := P.rdBn (Locks := Locks) hK
  rw [e0, ec]
  refine ⟨rc, P.rdSt hK, P.rdRv hK, rb, fun hb hn => P.rdNq hK ?_ hn⟩
  rw [← Al.read _ rb]; exact hb

end pre

/-! ## `PathObl` and `PathSide` -/

section obl
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {K : KLayoutV} {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat}
  {Locks : S → U64 → Prop}
variable {A : Type} (ar : machine.Arch A) (n : U64)

theorem vre_guard_at {R : U64 → Prop} {gS : machine.Store S} [GRd gS st R] (hK : RegionOKV K) {s x : S}
    (P : VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hx : (VxRS (st := st) K Locks s (L.nodeAt x (L.cpu x) layout.node.CUR_THREAD) ∧
      VxRS (st := st) K Locks s (stA (L.curW x)) ∧ VxRS (st := st) K Locks s (runVcpuA (L.curW x)) ∧
      VxRS (st := st) K Locks s (boundA (L.curW x)) ∧
      (L.mem x (boundA (L.curW x)) = n → n ≠ 0#u64 →
        VxRS (st := st) K Locks s (core.num.U64.wrapping_add n layout.ntfn.TAIL_STATE))))
    (hR : ∀ b, VxRS (st := st) K Locks s b → R b) (a : A) :
    vreBody S n ar gS x a = vreBody S n ar st x a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  simp only [vreBody]
  rw [localvm.arm_vm_entry_ready.guard x n (hR _ h1) (hR _ h2) (hR _ h3) (hR _ h4)
    (fun hb hn => hR _ (h5 hb hn))]

variable {cls : U64 → U64 → U64} {ko : U64 → Fl4Proofs.P2.Serial.ClsOwner U64} {User : U64 → Prop}

/-- **`PathObl` of `arm_vm_entry_ready`** (`Acc = True`, nothing written). -/
theorem vre_pathObl (hK : RegionOKV K) (m0 : U64 → U64) :
    PathObl st (vreBody S n ar) (fun _ => True) (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0)
      (· ∈ K.user) Locks (VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac) (VxRS (st := st) K Locks)
      (fun _ _ => False) (fun _ _ => False) where
  acc := fun s a r P h _ => by
    show vreBody S n ar (guard st (VxRS (st := st) K Locks s) (fun _ => False)) s a = ok r
    rw [vre_guard_at (R := VxRS (st := st) K Locks s) (gS := guard st (VxRS (st := st) K Locks s) (fun _ => False))
      ar n hK P (vre_altR (Locks := Locks) (cls := OwnMap.cls K.toKLayout) (ko := OwnMap.ko K.toKLayout m0)
      (User := (· ∈ K.user)) hK P (Alt.refl s) n) (fun _ h => h) a]
    exact h
  dec_alt := fun _ _ _ _ _ h => absurd trivial h
  read_own := fun _ _ _ h _ => h.2.2
  write_own := fun _ _ _ h _ => by rcases h with h | h <;> exact h.elim
  aligned := fun _ _ _ h => by rcases h with h | h <;> exact h.elim
  move := fun s a r P h => by
    have iR : GRd (mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0)
        (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y))) st (fun _ => True) :=
      { read := fun _ _ => rfl, read_pair := fun _ _ _ => rfl, ks_base := rfl, cur_cpu := rfl,
        frame_masks := rfl }
    rw [vre_guard_at (R := fun _ => True) (gS := mguard st (fun x y => StepOK (ownV K) (OwnMap.cls K.toKLayout)
      (OwnMap.ko K.toKLayout m0) (· ∈ K.user) (L.cpu s) (Locks s) (L.mem x) (L.mem y)))
      ar n hK P (vre_altR (Locks := Locks) (cls := OwnMap.cls K.toKLayout) (ko := OwnMap.ko K.toKLayout m0)
      (User := (· ∈ K.user)) hK P (Alt.refl s) n) (fun _ _ => trivial) a]
    exact h

/-- **`PathSide` of `arm_vm_entry_ready`**. -/
theorem vre_pathSide (hK : RegionOKV K) (hU : UserOKV K) (hLay : VxLay K) (m0 : U64 → U64)
    (hEU : ∀ s b v, VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac s → b ∈ K.user → Aligned b →
      VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac (L.wr s b v))
    (hlk : ∀ s b v, b ∈ K.user → Aligned b → Locks (L.wr s b v) = Locks s) :
    PathSide st (vreBody S n ar) (OwnMap.cls K.toKLayout) (OwnMap.ko K.toKLayout m0) (· ∈ K.user) Locks
      (VrePre st K T Cs Ω H Sg Rp Scs Nt Z Ac) (VxRS (st := st) K Locks) (fun _ _ => False) (fun _ _ => False) where
  read_aligned := fun s s' a r P Al h' => by
    have iR : GRd (guard st (fun b => Aligned b) (fun _ => True)) st (fun b => Aligned b) := inferInstance
    rw [vre_guard_at (R := fun b => Aligned b) (gS := guard st (fun b => Aligned b) (fun _ => True)) ar n hK P
      (vre_altR hK P Al n)
      (fun _ h => h.1) a]
    exact h'
  rs_aligned := fun _ _ _ h => h.1
  ko_aligned := fun x hx => vm_ko_aligned hK.base hLay.base m0 x hx
  user_free := fun s b v P hb hba => by
    have hl := hlk s b v hb hba
    obtain ⟨e1, -, -⟩ := vx_sets_wr (st := st) (Locks := Locks) hK hU hb hba v hl
    exact ⟨hEU s b v P hb hba, hl, e1, rfl, rfl⟩

end obl

end

end Fl4ProofsA64.P2.PathObl
