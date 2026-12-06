/-
P3 (AArch64, E0.5d): **`ARMPageDeriveSubframe` at a syscall entry** (`JSyscallA.frameDeriveSubA`): from the decode's
success (`vspace.decode_frame … = ok (Ok (), s3, a3)`), the Ok view of `derive_subframe_jA` (`ArchTopSubA`) gives the
arguments and the run, `decodeFinSubA` the final-state `SymL` / `SysL` / J7, and `JStage3A.deriveSubframeA` the
`JStage3A` at `s3`; the spec side is the decode's `deriveSubframe` invocation and `performDeriveSubframe`.

Named premises: none new (`hcO` is derived from the record, `OSOK.canon`, at the scope arm).
-/
import Fl4ProofsA64.P3.Stage3ArmSubframeA
import Fl4ProofsA64.P3.Stage3T3ArmsA
import Fl4ProofsA64.P3.Stage3FinA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

set_option maxHeartbeats 8000000 in
/-- **`ARMPageDeriveSubframe` at a syscall entry** (module docstring). -/
theorem JSyscallA.frameDeriveSubA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)}
    {stack : U64 → List U64} {κ : U64 → U64} {n : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {ar : machine.Arch A} (hA : P0.ArchTotal ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa))
      s a σ m)
    (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (cte : Fl4SpecA64.CslotPtr) (hab : AbsSlotA Z.th cte) (fp rt asid va : U64) (mp e : Bool)
    (hcap : capAtA (L.mem s) (cslotAddrA cte) = .Frame fp .Large rt false mp e asid va)
    (hcov : SlotCov st OS s (cslotAddrA cte)) (hcO : ∀ y ∈ OS, obj.sext48 y = ok y)
    (length buf : U64) (call : Bool) (ex : Aeneas.Std.Array obj.Slot 3#usize)
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS)
    (args : List U64) (hlen : length.val = args.length)
    (hargs : ∀ (i : U64) x, args[i.val]? = some x → msg.syscall_arg st s (L.curW s) buf i = ok x)
    (x0 : U64) (hx0 : Aeneas.Std.Array.index_usize ex 0#usize = ok x0)
    (xSlot : Fl4SpecA64.CapRef) (exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr))
    (hex : ExtraRelA Z.th (L.mem s) x0 (exs.map Prod.fst))
    {s3 : S} {a3 : A}
    (hdec : vspace.decode_frame st ar s a fl4_abi.label.ARMPageDeriveSubframe length (cslotAddrA cte)
      (.Frame fp .Large rt false mp e asid va) call buf ex = ok (core.result.Result.Ok (), s3, a3)) :
    ∃ (x : Fl4SpecA64.Tcb) (iv : Fl4SpecA64.Fl4SubframeInvocation) (σ3 : Fl4SpecA64.State Unit) (G2 : MdbGhostA),
      a3 = a ∧ σ.kheap σ.curThread = some (.tcb x) ∧
      Fl4SpecA64.setThreadState (Z := Unit) σ.curThread .restart σ =
        ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      (Fl4SpecA64.fl4ArchDecodeInvocation (Z := Unit) call (.ext .armPageDeriveSubframe) (args.map UScalar.bv) xSlot
        cte (absFrameE e (specPtr fp) (vmRightsOfA rt) (frameSizeOfA .Large) false (mapDataA mp asid va)) exs).run σ =
        ({(.ok (.deriveSubframe iv), σ)}, False) ∧
      ((), σ3) ∈ (Fl4SpecA64.performDeriveSubframe (Z := Unit) iv (stUpdA σ σ.curThread x .restart)).1 ∧
      JStage3A st AR { Z with G := G2 } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3 m ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 := by
  have hslot : cslotAddrA cte ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have hTr : TreeA st OS Z.G.chains Z.G.par s :=
    J.j.1.cdt.tree.grow J.j5.2.1 (fun x hx hn => J.j5.2.2 x hx hn)
  have hfp := J.toJStage3A.largeFrAlCanA hslot hcap
  have hj := derive_subframe_jA J.toJStage3A.toJEntA RS hTr J.j5.2.2 hcO cte hab fp rt asid va .Large false mp e hcap
    (fun _ _ => hfp) length buf call ex args hlen hargs x0 hx0 xSlot exs hex
  rw [decode_frame_subframeA ar length (cslotAddrA cte) fp rt asid va .Large false mp e call buf ex] at hdec
  obtain ⟨ha3, -, dest, radix, first, offset, count, a5, vm, hk, hst, hth, hr1, hr58, hcnt, hfc, hoff4, hvm13, hvmSp,
    hall, hins, hD⟩ := post_of_okA hj hdec
  have hd : syscall.decode_invocation st ar s a fl4_abi.label.ARMPageDeriveSubframe length (cslotAddrA cte)
      (.Frame fp .Large rt false mp e asid va) false call false false buf ex = ok (core.result.Result.Ok (), s3, a3) :=
    (decInv_frameA ar s a _ length _ fp .Large rt false mp e asid va false call false false buf ex).trans
      (by rw [decode_frame_subframeA ar length (cslotAddrA cte) fp rt asid va .Large false mp e call buf ex]; exact hdec)
  have hF : ∀ (σ' : Fl4SpecA64.State Unit), L.ksb s3 = L.ksb s ∧ ∃ Ac' : Set U64, SysL st H Z.Cs OS ia ie s3 ∧
      SymL st H Z.Cs s3 ∧ BXI st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac' s3 ∧
      Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s3 ∧ J7A st (J7R2A st ar hPl.ipa) Z H OS s3 σ' m :=
    fun σ' => J.decodeFinSubA hA hPl hslot hcap hext hcov
      ⟨fp, .Large, rt, false, mp, e, asid, va, rfl, rfl⟩ hd σ' m
  have hFin : ∀ s2, vspace.insert_subframes st (L.wr s (stA (L.curW s)) sched.TS_RESTART) (cslotAddrA cte) dest first
      (wa fp offset) count vm = ok s2 → s2 = s3 := fun s2 h => okinj (h.symm.trans hins)
  obtain ⟨x, s2, σ2, G2, hk', heq, hset, hs2, hm, J3, hbk⟩ := JStage3A.deriveSubframeA (J := J.toJStage3A) RS hnvm
    (ss := cte) hab (dest := dest) (r := radix.val) hth ⟨hr1, hr58⟩ (fp := fp) (rt := rt) (asid := asid) (va := va)
    (offset := offset) (first := first) (count := count) (vm := vm) (mp := mp) (e := e) hvm13 hcnt hfc hcO hoff4 hcap hall
    (fun s2 hs2 => by rw [hFin s2 hs2]; exact (hF σ).2.choose_spec.2.1)
    (fun s2 hs2 => by rw [hFin s2 hs2]; exact (hF σ).2.choose_spec.1)
    (fun s2 σ2 G2 hs2 _ => by rw [hFin s2 hs2]; exact (hF σ2).2.choose_spec.2.2.2.2)
  have hs23 : s2 = s3 := hFin s2 hs2
  subst hs23
  have hl : (((List.range' first.val count.val).map fun i =>
      ((specPtr dest : Fl4SpecA64.ObjRef), Fl4SpecA64.natToCref radix.val i)).length) = count.val := by simp
  refine ⟨x, ⟨cte, specPtr fp + offset.bv, vmRightsOfA vm, (List.range' first.val count.val).map fun i =>
    (specPtr dest, Fl4SpecA64.natToCref radix.val i)⟩, σ2, G2, ha3, hk', hset, hD, ?_, J3, hbk⟩
  unfold Fl4SpecA64.performDeriveSubframe
  dsimp only
  rw [hl, List.range_eq_range']
  exact hm

end

end

end Fl4ProofsA64.P3
