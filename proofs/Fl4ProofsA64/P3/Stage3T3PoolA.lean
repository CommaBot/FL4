/-
P3 (aarch64, Stage 5, line pool, D2): **the T3 wrapper of `ARMASIDControlMakePool`** at a syscall entry
(`Stage3ArmPoolA`'s `JStage3A.asidMakePoolA` on a `JSyscallA`). The entry's `RS`, `DecPre`, `SysPlace` come from the record
as in `untypedRetypeRstA` (the parent untyped is the first extra cap, the invoked slot holds the ASID control cap);
`othT`/`othC` are [S] one core. Output: the restart and perform of the spec, the decode run, `BodyKeepA`, and the whole record
at the grown sets over the dropped view `dropMA D m`.

Named premises: those of `asidMakePoolA` ([W] decode-site facts), [S] one core (`h1`, `hnN`) and [P] `hCs`. `hT` (`JStage3A.offAsE`), `hYAs` (`JStage3A.yNotAsW`) and `hcO` (`OSOK.canon`) are derived from the record, not premises. New module.
-/
import Fl4ProofsA64.P3.Stage3ArmPoolA
import Fl4ProofsA64.P3.Stage3T3ArmsA
import Fl4ProofsA64.P3.Stage3OffAsEA
import Fl4ProofsA64.P3.Stage3DelInA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif
  Fl4ProofsA64.P3.Sched Fl4Spec Fl4SpecA64 Classical

noncomputable section

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

theorem exAtA0_memA (ex : Aeneas.Std.Array obj.Slot 3#usize) : exAtA ex 0 ∈ ex.val := by
  unfold exAtA
  have h : 0 < ex.val.length := by rw [ex.property]; decide
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

set_option maxHeartbeats 8000000 in
/-- **MakePool at a syscall entry** (module docstring). -/
theorem JSyscallA.asidMakePoolA {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState} {ar : machine.Arch A}
    (hPl : ArchPlat ar) [Fact (n ≤ Fl4SpecA64.fl4A64Platform.numNodes)]
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    -- [S] one core (`h1`); [P] `hCs`
    (h1 : Fl4SpecA64.fl4A64Platform.numNodes = 1) (hCs : ∀ c ∈ Z.Cs, c.val < Fl4SpecA64.fl4A64Platform.numNodes)
    (hn : hPl.ipa.val = fl4A64Platform.s2IpaBits) (hnvm : L.mem s (stA (L.curW s)) ≠ sched.TS_RUNNING_VM)
    (cte : CslotPtr) (hab : AbsSlotA Z.th cte) (hcteC : capA st s (cslotAddrA cte) = .AsidControl)
    (hcov : SlotCov st OS s (cslotAddrA cte)) {ex : Aeneas.Std.Array obj.Slot 3#usize}
    (hext : ∀ x ∈ ex.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ ex.val, x ≠ 0#u64 → SlotCov st OS s x)
    {parent dest : CslotPtr} {frame fi i base : U64} (hAp : AbsSlotA Z.th parent) (hAd : AbsSlotA Z.th dest)
    (hdc : ∃ y ∈ OS, ∃ q r gs g : U64, capA st s y = .CNode q r gs g ∧ dest.1 = specPtr q)
    (hCp : ∃ pp, parent.1 = specPtr pp ∧ Z.th pp = some (.cnode parent.2.length))
    (hCd : ∃ pd, dest.1 = specPtr pd ∧ Z.th pd = some (.cnode dest.2.length)) (hdr : dest.2.length ≠ 0)
    (length buf : U64) (block call cd fp : Bool)
    (hx0 : exAtA ex 0 ≠ 0#u64) (hx1 : exAtA ex 1 ≠ 0#u64) (hlen2 : length ≥ 2#u64) {a0 a1 : U64}
    (ha0 : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok a0) (ha1 : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok a1)
    (hpa : cslotAddrA parent = exAtA ex 0) (hcp : capA st s (cslotAddrA parent) = .Untyped frame 12#u64 fi false)
    (hnc : cdt.ensure_no_children st s (cslotAddrA parent) = ok (core.result.Result.Ok ()))
    (hiOk : vspace.decode_loop0 st s 0#u64 = ok i) (hi : i.val < 128) (hfree : L.mem s (atAF (L.ksb s) i) = 0#u64)
    (hbaseOk : (i <<< vspace.ASID_LOW_BITS : Result U64) = ok base) (hbase : base.val = i.val * 512)
    (hlt : cspace.lookup_slot_for_cnode_op st s false (capA st s (exAtA ex 1)) a0 a1 =
      ok (core.result.Result.Ok (cslotAddrA dest)))
    (hcd : capA st s (cslotAddrA dest) = .Null) :
    ∃ (x : Tcb) (s3 : S) (σ3 : State Unit) (Zn : XSetsA) (Ac' : Set U64),
      σ.kheap σ.curThread = some (.tcb x) ∧
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), stUpdA σ σ.curThread x .restart)}, False) ∧
      syscall.decode_invocation st ar s a fl4_abi.label.ARMASIDControlMakePool length (cslotAddrA cte) .AsidControl
        block call cd fp buf ex = ok (core.result.Result.Ok (), s3, a) ∧
      (.ok ([] : List Data), σ3) ∈ ((fl4ArchPerformInvocation (Z := Unit)
        (.spec (.invokeASIDControl (.makePool (specPtr frame) dest parent (asidOfA base))))).run
          (stUpdA σ σ.curThread x .restart)).1 ∧
      Sched.BodyKeepA (stUpdA σ σ.curThread x .restart) σ3 ∧
      Zn = { dropZA (utDA frame 12) Z with Pp := insert frame (dropZA (utDA frame 12) Z).Pp, G := Zn.G } ∧
      JStage3A st AR Zn (PoolH (dropHA (utDA frame 12) H) frame 12) (dropSetA (utDA frame 12) OS)
        (utUserA (PoolH (dropHA (utDA frame 12) H) frame 12) U) Ac' (insert frame (dropSetA (utDA frame 12) Pp))
        Tb Lv ia ie (dropSetA (utDA frame 12) N) (dropSetA (utDA frame 12) E) (dropSetA (utDA frame 12) Rp)
        (dropBfA (utDA frame 12) Bf) stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s3 a σ3
        (dropMA (utDA frame 12) m) := by
  have hslot : cslotAddrA cte ∈ OS := J.j5.2.1 _ (hab.isSlot J.j.1.place)
  have hpar : cslotAddrA parent ∈ OS := J.j5.2.1 _ (hAp.isSlot J.j.1.place)
  have RS := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  have D0 := J.decPreA hslot hext
  rw [hcteC] at D0
  have P0 := J.toJStage3A.sysPlace hext hslot hcov
  have Dp := J.decPreA hpar hext
  rw [hcp] at Dp
  have hmem : cslotAddrA parent ∈ ex.val := hpa ▸ exAtA0_memA ex
  have Pp' := J.toJStage3A.sysPlace hext hpar (hSC _ hmem (hpa ▸ hx0))
  have hcpu : L.cpu s ∈ Z.Cs := J.j.1.sch.cpuCs
  have hone : ∀ c ∈ Z.Cs, c = L.cpu s := fun c hc =>
    UScalar.eq_of_val_eq (by have := hCs c hc; have := hCs _ hcpu; omega)
  have K := JStage3A.asidMakePoolA J.toJStage3A RS J.toJStage3A.offAsE J.toJStage3A.yNotAsW
    (fun y hy => OSOK.canon J.sys.ent.os J.toJStage3A.winOK hy) hAp hAd hdc Dp Pp'
    (fun c hc hne => absurd (hone c hc) hne) (fun c hc hne => absurd (hone c hc) hne) hn hnvm hCp hCd hdr
    length buf cte block call cd fp D0 P0 hSC hx0 hx1 hlen2 ha0 ha1 hpa hcp hnc hiOk hi hfree hbaseOk hbase hlt hcd
  obtain ⟨res, hdec, post⟩ := spec_existsA K
  obtain ⟨σ1, hst, ⟨x, hkx, eσ⟩, σ', rv, hrun, hBK, Zn, Ac', hres, hZn, -, hrec⟩ := post
  have hrv := poolPerform_rvA hrun
  subst hrv
  rw [hres] at hdec
  subst eσ
  exact ⟨x, res.2.1, σ', Zn, Ac', hkx, hst, hdec, hrun, hBK, hZn, hrec⟩

end

end

end Fl4ProofsA64.P3
