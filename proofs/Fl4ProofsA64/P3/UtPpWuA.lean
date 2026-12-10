/-
P3 (aarch64, A64-P3 Untyped, J8 `hW`): **the record across the preemption point's `WORK_UNITS` write**.

* `JStage3A.of_workUnitsA`: `JStage3A` (concrete J5, J7 at `J7R2A`) and `SymL` after FL4's `ks_set WORK_UNITS`; the
  spec state is unchanged. The record without `SysL` is the shared `JStage3TA.workUnitsA` (`P3/Stage3PreemptTA`);
  only `SysL`'s preservation is proved here.
* **`UtRstInvA.workUnitsA`**: the reset loop's invariant after the write, and the `OS` caps — `preemption_point_refinesA`'s
  `hW` for `R := UtRstInvA`.

Named premises:
* [J] `hvw`: no word of `sys.ent.vs`'s pools and tables, and no ASID-table word, is `WORK_UNITS`.

New theorems only.
-/
import Fl4ProofsA64.P3.UtRec6KeepA
import Fl4ProofsA64.P3.Stage3Rec5A
import Fl4ProofsA64.P3.UtResetA
import Fl4ProofsA64.P3.UtRstReadyA
import Fl4ProofsA64.P3.Stage3RestartA
import Fl4ProofsA64.P3.Stage3PreemptTA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

set_option maxRecDepth 100000

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s : S} {a : A} {σ : State Unit} {m : McState} {Rq Nt : Set U64}
  {ex : Aeneas.Std.Array obj.Slot 3#usize} {x : U64}

set_option maxHeartbeats 2000000 in
/-- **`JStage3A` across the `WORK_UNITS` write** (module docstring). -/
theorem JStage3A.of_workUnitsA
    (sact : SActA σ) (noSwitch : ∀ u, σ.schedulerAction ≠ .switchThread u)
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    (P : SysPlace st H Z.Cs H.frame Rq Nt OS s ex x) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hvw : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ wa (L.ksb s) layout.ks.WORK_UNITS) (v : U64) :
    JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA))
        (L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v) a σ m ∧
      SymL st H Z.Cs (L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v) ∧
      OSKeep st OS s (L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v) := by
  obtain ⟨wu, ewu⟩ : ∃ wu, wu = wa (L.ksb s) layout.ks.WORK_UNITS := ⟨_, rfl⟩
  rw [← ewu]
  have hblk := BXI.blk J.sys.ent.bxi
  obtain ⟨ha, hΩ, hnS⟩ := ks_work_units hblk
  rw [← ewu] at ha hΩ hnS
  have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
  have e40 : (layout.ks.WORK_UNITS : U64).val = 40 := by unfold layout.ks.WORK_UNITS; rfl
  have wv : wu.val = (L.ksb s).val + 40 := by
    rw [ewu, wa_valP, e40]; exact Nat.mod_eq_of_lt (by omega)
  have kb : L.ksb (L.wr s wu v) = L.ksb s := L.ksb_wr _ _ _
  have hw : WritesIn st s (L.wr s wu v) (· = wu) := writesIn_wr ha
  have memk : ∀ b, Aligned b → b ≠ wu → L.mem (L.wr s wu v) b = L.mem s b := fun b hb ne => hw.mem_eq hb ne
  have C := LvC.of_blk hblk
  -- the system invariants
  have blk2 := blk_capw_wr (st := st) (v := v) hblk ha (Or.inr ⟨hΩ, hnS⟩)
  have d : DFB st H Z.Cs (L.curW s) ∅ (· = wu) s (L.wr s wu v) :=
    DFB.ofBw C hw fun b e => by rw [e]; exact ⟨hΩ, hnS⟩
  have hKo : ∀ o : U64, o.val ∈ (∅ : Set Nat) → o.val < 224 → ∀ y ∈ OS,
      ¬ (y.val ≤ (wa (L.ksb s) o).val ∧ (wa (L.ksb s) o).val < y.val + 32) :=
    fun _ h => absurd h (Set.notMem_empty _)
  have hBo : ∀ y ∈ OS, ∀ b : U64, y.val ≤ b.val → b.val < y.val + 32 → ¬ b = wu := by
    intro y hy b h1 h2 e
    refine J.sys.sysl.ly.kslo layout.ks.WORK_UNITS (by rw [e40]; omega) y hy ?_
    rw [← ewu, ← e]
    exact ⟨h1, h2⟩
  obtain ⟨sysl2, Y2⟩ := SysL.dfB P J.sys.ent.bxi hrun hKo (fun b e => by rw [e]; exact ⟨hΩ, hnS⟩) hBo J.sys.sysl Y d
  -- the record without `SysL` across the write is the shared module's
  have T := (J.toTA sact noSwitch).workUnitsA hvw v
  rw [← ewu] at T
  have X := utTA_extraA J T.1 rfl
  have K6 := utRec6_keepA J (s' := L.wr s wu v) (σ' := σ) (fun u hu => T.2.capA hu) rfl
    (fun u hu o ho h8 => by
      obtain ⟨-, -, al, -, ap⟩ := utVc_wordA J hu ho h8
      refine memk _ al (fun e => ap layout.ks.WORK_UNITS (by rw [e40]; omega) ?_)
      rw [← ewu, e])
    (fun t ht K hK => by
      have k : K.val < 4096 ∧ K.val % 8 = 0 := by rcases hK with rfl | rfl <;> simp
      obtain ⟨al, out⟩ := utT_wordA J ht k.1 k.2
      refine memk _ al (fun e => ?_)
      rw [e, wv] at out
      omega)
  refine ⟨T.1.toJA sysl2 X.1 X.2.1 (heapWin := J.heapWin) (coresAll := J.coresAll)
    (utWin := K6.1) (devWin := J.devWin.keepA (fun u hu => T.2.capA hu)) (vcBack := K6.2.1) (runBack := K6.2.2.1) (vcSnap := K6.2.2.2.1) (vcOS := J.vcOS)
    (userFr := K6.2.2.2.2) (frTh := J.frTh.keepA (fun u hu => T.2.capA hu) fun _ _ e => e) (bfSpec := J.bfSpec)
    (ptCapIn := fun y hy q asid va h => J.ptCapIn y hy q asid va ((T.2.capA (J.j5.2.1 y hy)).symm.trans h))
    (symL := Y2)
    (fhOK := fun t ht => by
      rw [T.2.capA (J.j5.2.1 _ (isSlot_fhA ((J.sr.thT t).2 ht)))]
      exact J.fhOK t ht)
    (vfh := J.vfh.keepW (th := Z.th) (fun t ht => (J.sr.thT t).2 ht) fun y hy => T.2.capA (J.j5.2.1 y hy))
    (zwf := J.zwf.keepW fun y hy => T.2.capA (J.j5.2.1 y hy))
    (schedValid := J.schedValid), Y2, T.2⟩

/-- **The reset loop's invariant across the `WORK_UNITS` write** (`preemption_point_refinesA`'s `hW`). -/
theorem UtRstInvA.workUnitsA {p sb x : U64} {i : U64} {s s1 : S} {a : A} {σ : State Unit}
    (I : UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s a σ i)
    (hvw : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ wa (L.ksb s) layout.ks.WORK_UNITS) {v : U64}
    (h : obj.ks_set st s layout.ks.WORK_UNITS v = ok s1) :
    UtRstInvA (ar := ar) st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n nA m p sb x Rq Nt ex s1 a σ i ∧
      ∀ y ∈ OS, capA st s1 y = capA st s y := by
  have e1 : s1 = L.wr s (wa (L.ksb s) layout.ks.WORK_UNITS) v := by
    have g := eq_of_spec_fd (obj.ks_set.spec (st := st) s layout.ks.WORK_UNITS v)
    exact okinj (h.symm.trans g)
  obtain ⟨J2, Y2, osk⟩ := JStage3A.of_workUnitsA I.sact I.noSwitch I.rec_ I.place I.symL I.run hvw v
  rw [← e1] at J2 Y2 osk
  have kb : L.ksb s1 = L.ksb s := by rw [e1]; exact L.ksb_wr _ _ _
  have cpu : L.cpu s1 = L.cpu s := by rw [e1]; exact L.cpu_wr _ _ _
  have hblk := BXI.blk I.rec_.sys.ent.bxi
  obtain ⟨ha, hΩ, -⟩ := ks_work_units hblk
  have C := LvC.of_blk hblk
  have hom := C.om _ hΩ
  obtain ⟨wu, ewu⟩ : ∃ wu, wu = wa (L.ksb s) layout.ks.WORK_UNITS := ⟨_, rfl⟩
  rw [← ewu] at ha hom
  have memk : ∀ b : U64, Aligned b → b.val ≠ wu.val → L.mem s1 b = L.mem s b := fun b hb ne => by
    rw [e1, ← ewu]; exact L.mem_wr_ne ha hb (fun e => ne e.symm)
  have curW : L.curW s1 = L.curW s := by
    have hc := I.rec_.sq.cur
    have nd := I.rec_.sq.nodes _ hc
    have d : layout.node.CUR_THREAD.val < 4288 := by simp [layout.node.CUR_THREAD]
    have al := nodeAt_aligned nd d (by simp [layout.node.CUR_THREAD])
    have g : (L.nodeAt s (L.cpu s) layout.node.CUR_THREAD).val =
        L.nodeBase s (L.cpu s) + layout.node.CUR_THREAD.val := nodeAt_val nd d
    unfold LawfulStore.curW
    rw [cpu, nodeAt_of_ksb kb]
    refine memk _ al (fun e => ?_)
    have k := hom.2.2 _ hc
    omega
  have run : Runnable (L.mem s1 (stA (L.curW s1))) := by
    have ct := I.rec_.sq.curT
    have hta := I.rec_.sq.tcbs _ ct
    have al : Aligned (stA (L.curW s)) := by rw [stA_eq]; exact field_aligned hta (by simp) (by simp)
    have f := hta.fits
    have ev : (stA (L.curW s)).val = (L.curW s).val + 3328 := by
      rw [stA_eq]; exact Notif.tfield_val hta (by decide : (3328#u64 : U64).val < 4096)
    have k : wu.val < (L.curW s).val ∨ (L.curW s).val + 2 ^ 12 ≤ wu.val := hom.2.1 _ ct
    have ne : (stA (L.curW s)).val ≠ wu.val := fun e => by omega
    rw [curW, memk _ al ne]
    exact I.run
  refine ⟨?_, fun y hy => osk.capA hy⟩
  exact
    { sact := I.sact
      noSwitch := I.noSwitch
      rec_ := J2
      symL := Y2
      clr := ⟨I.clr.obj, fun c hc => by
        have := I.clr.nodes c hc
        unfold LawfulStore.nodeBase at this ⊢
        rw [kb]; exact this, by rw [kb]; exact I.clr.ks⟩
      place := SysPlace.keepO I.place osk kb
      run := run
      cap := by rw [osk.capA I.place.src]; exact I.cap
      noch := by
        have J := I.rec_
        have htr : TreeA st OS Z.G.chains Z.G.par s :=
          J.j.1.cdt.tree.grow J.j5.2.1 (fun y hy hn => J.j5.2.2 y hy hn)
        have hx : x ∈ OS := I.place.src
        have hxG : x ∈ Z.G.chains.flatten :=
          (htr.lk.members x).2 ⟨hx, by rw [I.cap]; exact fun e => by cases e⟩
        have x0 : x ≠ 0#u64 := I.place.os.nz x hx
        rw [utNoChild_congrA (s := s) (s' := s1) (x := x) (fun y hy h0 => ?_) x0]
        · exact I.noch
        · have hyO : y ∈ OS := by
            rcases hy with e | e
            · rw [e]; exact hx
            · rw [e]
              exact ((htr.lk.members _).1 (htr.lk.next_memA hxG (e ▸ h0))).1
          have k := osk y hyO
          exact ⟨k.1, k.2.1, k.2.2.2⟩
      heap := I.heap
      link := I.link
      orig := I.orig
      zero := I.zero }

end

end

end Fl4ProofsA64.P3
