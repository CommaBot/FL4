/-
P1 (aarch64, Wave 20 slot 3): **`SysPlace` after the CNode `Copy` / `Mint` arm of `decode_invocation`** (second part; the `CapTy`
facts are `S1aSysPlaceCp`).

* **`CpSl`**: the arm's slot fact: every `OS` cap kept, or a `Q` cap at an `OS` slot `dest`, the source unchanged or an
  `Untyped` (a full index), every other slot kept. **`SlotTy.ofCp`**: `SlotTy.ofXfer`'s proof with the destination's typing
  from `Q = CapTy`.
* **`cnode.decode_copy.cpSl`** / **`syscall.decode_invocation.cnode_cpTy`**: Copy / Mint keep `CpSl` (the `insert_with_cap` step
  by `cdt.insert_with_cap.lrF`, the `move_cap` step is vacuous at these labels).
* **`syscall.decode_invocation.cnode_cpPlace`**: the arm's end state is `SysPlace` (`SlotTy.ofCp` at the arm's `MdbS`, the
  state block's base kept by `TabKeep`).
Named premises: none new (the arm's, as `cnode_armQIKAt`). New file only.
-/
import Fl4ProofsA64.P1.S1aSysPlaceCp

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P1.W7.R.ST
open fl4_core_a64 Fl4ProofsA64.P0.Consts Fl4Proofs.P3

variable {S : Type _} {st : machine.Store S} [L : LawfulStore st] {H : Heap}
  {Cs OS Vc Ub U Ac Pt : Set U64} {ia ie : Nat}
  {A : Type _} {ar : machine.Arch A} {T Ω Sg Rp Nt : Set U64}

variable (st) in
/-- **The CNode Copy / Mint arm's slot fact** (module docstring). -/
def CpSl (OS : Set U64) (Q : capability.Cap → Prop) (s r : S) : Prop :=
  (∀ z ∈ OS, capA st r z = capA st s z) ∨ ∃ src ∈ OS, ∃ dest ∈ OS, src ≠ dest ∧ Q (capA st r dest) ∧
    (capA st r src = capA st s src ∨ ∃ p b i d, capA st r src = .Untyped p b i d) ∧
    ∀ z ∈ OS, z ≠ src → z ≠ dest → capA st r z = capA st s z

local notation "wa" => core.num.U64.wrapping_add

/-- **`SlotTy` from the arm's slot fact** (`SlotTy.ofXfer`'s proof). -/
theorem SlotTy.ofCp {s s' : S} (hO : OSOK T Ω Sg OS) (hT : SlotTy st T Ω Sg H Rp Nt OS s)
    (hm : MdbS st OS s') (X : CpSl st OS (CapTy T Ω Sg H Rp Nt OS) s s') : SlotTy st T Ω Sg H Rp Nt OS s' := by
  have cap : ∀ z ∈ OS, CapTy T Ω Sg H Rp Nt OS (capA st s' z) := by
    intro z hz
    rcases X with same | ⟨src, hs, dest, hd, -, new, turned, others⟩
    · rw [same z hz]; exact (hT z hz).capTy
    · by_cases e1 : z = dest
      · subst e1; exact new
      · by_cases e2 : z = src
        · subst e2
          rcases turned with e | ⟨p, b, i, d, hd'⟩
          · rw [e]; exact (hT z hz).capTy
          · rw [hd']; exact capTy_triv (Or.inr (Or.inr (Or.inr rfl)))
        · rw [others z hz e2 e1]; exact (hT z hz).capTy
  intro z hz
  obtain ⟨l1, l2⟩ := hm.lnk hO hz
  refine SlotOK.ofCap (cap z hz) ?_ fun n e => ?_
  · by_cases e : L.mem s' (wa z 16#u64) = 0#u64
    · exact Or.inl e
    · exact Or.inr (l1 e)
  · have e' : sxF (L.mem s' (wa z 24#u64)) = n := okinj ((sext48_eq _).symm.trans e)
    subst e'
    by_cases e0 : NxA st s' z = 0#u64
    · exact Or.inl e0
    · exact Or.inr (l2 e0)

section steps
variable (hO : OSOK H.tcbs H.omega H.frame OS) (hW : WinOK H.tcbs H.omega) {s : S}
  (hm : MdbST st OS s) (hT : SlotTy st H.tcbs H.omega H.frame H H.replies H.ntfns OS s) {lbl len buf dest : U64}
  (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
include hO hW hm hT hl

/-- **Copy / Mint's `insert_with_cap` step keeps `CpSl`.** -/
theorem cpInsCp (hd : dest ∈ OS) :
    CpInsR st OS s lbl len buf dest (fun s2 => sched.set_thread_state st s (L.curW s) sched.TS_RESTART = ok s2)
      (CpSl st OS (CapTy H.tcbs H.omega H.frame H H.replies H.ntfns OS) s) := by
  have hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
  intro s2 v nc er k2 _ hv hs0 hd0 he hn0
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  have hw2 := cnode.copied_cap.wf (st := st) s lbl len buf v (capA st s v) (cnode.copied_cap.lblF hl4 hwf he) hwf
  have ty := cnode.copied_cap.ty (st := st) (T := H.tcbs) (Ω := H.omega) (Sg := H.frame) (H := H) (Rp := H.replies)
    (Nt := H.ntfns) (OS := OS) s lbl len buf v (capA st s v)
  rw [he, WP.spec_ok] at hw2 ty
  have hsd : v ≠ dest := fun e => hs0 (by rw [e]; exact hd0)
  obtain ⟨-, nn⟩ := (hm.mdbS.keep k2).lnk hO hv
  refine WP.spec_mono (cdt.insert_with_cap.lrF hO (LR.self s2) hv hd hsd (hO.canon hW hd) (k2.capA hv) hs0
    (hw2 nc false rfl).2 nn) ?_
  rintro s' ⟨-, -, ed, -, -, ek, es⟩
  refine Or.inr ⟨v, hv, dest, hd, hsd, ?_, es.imp_left fun e => e.trans (k2.capA hv), fun z hz n1 n2 =>
    (ek z hz n1 n2).trans (k2.capA hz)⟩
  rw [ed]
  exact ty nc rfl (hT v hv).capTy

variable {Q : U64 → U64 → List U64} {Rq : U64 → List U64} {X : Set U64}
  {extra : Aeneas.Std.Array obj.Slot 3#usize}

/-- **Copy / Mint's `decode_copy` keeps `CpSl`.** -/
theorem cnode.decode_copy.cpSl (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hd : dest ∈ OS) :
    cnode.decode_copy st s lbl len buf extra dest ⦃ r =>
      CpSl st OS (CapTy H.tcbs H.omega H.frame H H.replies H.ntfns OS) s r.2 ⦄ := by
  have hl4 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
  refine cnode.decode_copy.genR hO q (Or.inl fun _ _ => rfl)
    (fun sl hsl hs0 i d => lookup_src_in hT _ (RootOK.of_slot hT (hx sl hsl hs0) (capA_eq s sl)) i d) ?_
    (cpInsCp hO hW hm hT hl hd)
  intro s2 v nc er k2 _ hv hs0 hd0 he hn0
  exfalso
  have hwf : CapRt.EncWf (capA st s v) := CapRt.decodeF_encWf _ _
  exact lbl_mv_ne hl (cnode.copied_cap.lblT hl4 hwf he)

/-- **Copy / Mint's `cnode.decode` keeps `CpSl`.** -/
theorem cnode.decode.cpSl (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq)
    (hx : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (a : A) (c : capability.Cap) (root : RootOK OS c) :
    cnode.decode st ar s a lbl len c buf extra ⦃ _ s' _ =>
      CpSl st OS (CapTy H.tcbs H.omega H.frame H H.replies H.ntfns OS) s s' ⦄ :=
  cnode.decode.copyG (P := CpSl st OS (CapTy H.tcbs H.omega H.frame H H.replies H.ntfns OS) s) (Or.inl fun _ _ => rfl) a
    (hl.elim Or.inl fun h => Or.inr (Or.inl h)) c (lookup_tgt_in hT c root)
    fun _ hd => cnode.decode_copy.cpSl hO hW hm hT hl q hx hd

end steps

/-- **The CNode `Copy` / `Mint` arm of `decode_invocation` keeps `SysPlace`** (module docstring). -/
theorem syscall.decode_invocation.cnode_cpPlace {Ub Pt : Set U64} {s : S} {cap : capability.Cap}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (D : DecPre st H.tcbs Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits U Ac s cap extra)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) (B : SysL st H Cs OS ia ie s) (Y : SymL st H Cs s)
    (hvr : VrOK H.omega H.frame H.scs H.scBits OS Vc Ub (L.ksb s) Pt) (hcap : obj.Slot.cap st slot s = ok cap)
    (a : A) {lbl : U64} (hl : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint)
    (hf : capFam cap = .cnode) (len : U64) (blk call don fp : Bool) (buf : U64) :
    syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ⦄ := by
  have hl5 : lbl = fl4_abi.label.CNodeCopy ∨ lbl = fl4_abi.label.CNodeMint ∨ lbl = fl4_abi.label.CNodeMove ∨
      lbl = fl4_abi.label.CNodeMutate ∨ lbl = fl4_abi.label.CNodeRotate := hl.elim Or.inl fun h => Or.inr (Or.inl h)
  obtain ⟨Q, Rq, q⟩ := D.bxi.1
  have arm : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      ArmQIAt st H Cs OS Vc ia ie s s' ∧ TabKeep st s s' ∧ ArmVsK st H OS Vc s s' ⦄ :=
    syscall.decode_invocation.cnode_armQIKAt D P B Y hvr a len blk call don fp buf hl5 hf hcap
  have cp : syscall.decode_invocation st ar s a lbl len slot cap blk call don fp buf extra ⦃ _ s' _ =>
      CpSl st OS (CapTy H.tcbs H.omega H.frame H H.replies H.ntfns OS) s s' ⦄ :=
    syscall.decode_invocation.cnodeG (P := CpSl st OS (CapTy H.tcbs H.omega H.frame H H.replies H.ntfns OS) s)
      (Or.inl fun _ _ => rfl) a len slot cap blk call don fp buf extra hf
      (cnode.decode.cpSl P.os P.win B.sys.stz.1.1 P.ty hl q P.ext a cap (RootOK.of_slot P.ty P.src hcap))
  refine WP.spec_mono (WP.spec_and arm cp) ?_
  rintro ⟨_, s', _⟩ ⟨⟨A1, tab, -⟩, X⟩
  exact { heap := P.heap, os := P.os, win := P.win, ty := SlotTy.ofCp P.os P.ty A1.1.sys.stz.1.1.mdbS X,
          core0 := P.core0, ext := P.ext, src := P.src, slotw := P.slotw, wu := by rw [tab.1]; exact P.wu }

/-- **`set_thread_state t v` keeps `SysPlace`** (it writes `t`'s `STATE` word and the core's `SCHED_ACTION` word: `OSKeep`;
the state block's base is kept). With `v = TS_RUNNING`: the tail of `handle_invocation`. -/
theorem sched.set_thread_state.sysPlace {X : Set U64} {Q : U64 → U64 → List U64} {Rq : U64 → List U64}
    {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64} {s : S}
    (q : SchedQueuesInvX st H.tcbs Cs H.omega H X s Q Rq)
    (P : SysPlace st H Cs H.frame H.replies H.ntfns OS s extra slot) {t : U64} (ht : t ∈ H.tcbs) (v : U64) :
    sched.set_thread_state st s t v ⦃ s' => SysPlace st H Cs H.frame H.replies H.ntfns OS s' extra slot ⦄ :=
  WP.spec_mono (sts_fine s t v (q.nodes _ q.cur) (q.tcbs t ht)) fun _ w =>
    P.keepO (stt_osk P.os q ht w) w.1

end Fl4ProofsA64.P1.W7.R.ST
