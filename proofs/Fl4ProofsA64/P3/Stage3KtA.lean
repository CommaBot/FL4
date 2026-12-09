/-
P3 (aarch64, record edit #5 step A): **the unified record with kernel tables added to the heap** (`KtH H Kt`: an
`other 12` object at every table of `Kt`, A64 P1's `KtOut` placement). Used by the `w1` witness, whose record heap is
`KtH (w1H …) {kt}` so that J7's `S1aR2` / `KTab` part can name the one kernel table of `w1Ar ar`.

* **`JStage3EntryA.addKt`**: every field of the entry record at `H` holds at `KtH H Kt`; J5 and J7 are supplied at the
  new heap. Side conditions beyond `KtOut`: the user words `U` are off the kernel tables, and no device frame cap
  names one.

New module; no existing statement changed.
-/
import Fl4ProofsA64.P3.Stage3A
import Fl4ProofsA64.P3.Stage3D1bA
import Fl4ProofsA64.P1.S1aKTab
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3.Endp Fl4ProofsA64.P3.Notif

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

theorem CapKindA.monoH {H H' : Heap} {c : capability.Cap} (hg : ∀ q k, H q = some k → H' q = some k)
    (h : CapKindA H c) : CapKindA H' c :=
  ⟨fun p b x y z w e => hg _ _ (h.1 p b x y z w e), fun p b x y e => hg _ _ (h.2.1 p b x y e),
    fun p g e => hg _ _ (h.2.2.1 p g e), fun p sz e => hg _ _ (h.2.2.2.1 p sz e), h.2.2.2.2⟩

theorem PtHA.monoH {H H' : Heap} {P : Set U64} (hg : ∀ q k, H q = some k → H' q = some k) (h : PtHA H P) :
    PtHA H' P := fun p hp => by
  obtain ⟨q, z, hq, h1, h2⟩ := h p hp
  exact ⟨q, z, hg _ _ hq, h1, h2⟩

theorem PoolOff.addKt {H : Heap} {Cs OS Vc Ub Kt : Set U64} {s : S} (X : KtOut st H Cs OS Vc Ub Kt s)
    (h : PoolOff st H Cs OS s) : PoolOff st (KtH H Kt) Cs OS s := fun i =>
  WP.spec_mono (h i) fun _ hp hne asid =>
    have w := hp hne asid
    ⟨w.al, X.addOKP.omega_sub w.om, by rw [X.addOKP.frame_eq_other]; exact w.sg, w.os, w.ks⟩

/-- A `KtOut` placement needs no user-word set. -/
theorem KtOut.noUb {H : Heap} {Cs OS Vc Ub Kt : Set U64} {s : S} (X : KtOut st H Cs OS Vc Ub Kt s) :
    KtOut st H Cs OS Vc ∅ Kt s :=
  ⟨X.al, X.fits, X.nz, X.fresh, X.disj, X.nodes, X.ks, X.ut, X.os, X.vc, fun _ _ _ h => absurd h (Set.notMem_empty _)⟩

/-- **The entry record with the kernel tables added** (module docstring). -/
theorem JStage3EntryA.addKt {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64}
    {Lv : U64 → Nat} {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
    {κ : U64 → U64} {n : Nat} {J5 J7 J5' J7' : JSlotA S} {s : S} {a : A} {σ : Fl4SpecA64.State Unit}
    {m : Fl4SpecA64.McState} {Kt : Set U64}
    (J : JStage3EntryA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5 J7 s a σ m)
    (X : KtOut st H Z.Cs OS Z.V ∅ Kt s) (hvf : ∀ v ∈ Z.V, v.val + 4096 ≤ 2 ^ 64)
    (hU : ∀ q ∈ Kt, ∀ b ∈ U, b.val < q.val ∨ q.val + 4096 ≤ b.val)
    (hKw : ∀ q ∈ Kt, layout.PPTR_BASE.val ≤ q.val ∧ q.val + 4096 ≤ layout.PPTR_BASE.val + 2 ^ 44)
    (hdev : ∀ y ∈ OS, ∀ p size rights mapped ept asid va,
      capA st s y = .Frame p size rights true mapped ept asid va → p ∉ Kt)
    (h5 : J5' Z (KtH H Kt) OS s σ m) (h7 : J7' Z (KtH H Kt) OS s σ m) :
    JStage3EntryA st AR Z (KtH H Kt) OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n J5' J7' s a σ m := by
  have Aok := X.addOKP
  have eT : (KtH H Kt).tcbs = H.tcbs := Aok.tcbs_eq (by simp)
  have eS : (KtH H Kt).scs = H.scs := Aok.scs_eq (by simp)
  have eR : (KtH H Kt).replies = H.replies := Aok.replies_eq (by simp)
  have eN : (KtH H Kt).ntfns = H.ntfns := Aok.ntfns_eq (by simp)
  have eZ : (KtH H Kt).scBits = H.scBits := Aok.scBits_eq (by simp)
  have eF : (KtH H Kt).frame = H.frame := Aok.frame_eq_other
  have hg := X.hg
  have oS := Aok.omega_sub
  have E0 := J.sys.ent
  have newOm : ∀ b ∈ (KtH H Kt).omega, b ∈ H.omega ∨ (Aligned b ∧ ∃ q ∈ Kt, q.val ≤ b.val ∧ b.val < q.val + 4096) :=
    fun b hb => (Aok.omega_other hb).imp id fun ⟨hal, q, hq, h1, h2⟩ =>
      ⟨hal, q, hq, h1, by simpa [HKind.bits] using h2⟩
  have sq' : ∀ Q R, SchedQueuesInv st H.tcbs Z.Cs H.omega H s Q R →
      SchedQueuesInv st (KtH H Kt).tcbs Z.Cs (KtH H Kt).omega (KtH H Kt) s Q R := fun Q R h0 => by
    rw [eT]
    exact
      { h0 with
        eps := h0.eps.addOther (by simp) Aok E0.heap fun a ha => (Aok.omega_other ha).imp id
          fun ⟨hal, q, hq, h1, h2⟩ => ⟨q, hq, hal, h1, by simpa [HKind.bits] using h2⟩
        omega := fun b hb => by
          rcases newOm b hb with hb | ⟨hal, q, hq, h1, h2⟩
          · exact h0.omega b hb
          · refine ⟨hal, fun t ht => ?_, fun c hc => ?_⟩
            · have := Aok.disjH q hq t .tcb ht
              rw [show (HKind.tcb).bits = 12 from rfl, show (HKind.other 12).bits = 12 from rfl] at this; omega
            · have := Aok.nodes q hq c hc; rw [show (HKind.other 12).bits = 12 from rfl] at this; omega }
  have bxi' : BXI st (KtH H Kt).tcbs Z.Cs (KtH H Kt).omega (KtH H Kt) (KtH H Kt).frame (KtH H Kt).replies
      (KtH H Kt).scs (KtH H Kt).ntfns (KtH H Kt).scBits Ac s := by
    have h := E0.bxi
    have h' : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩
    have g := BlkOK.addOther (N := (· ∈ Kt)) (z := 12) Aok E0.heap h'
    exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.2, g.2.2.2.1⟩
  have user' : Fl4ProofsA64.P1.UserOK st (KtH H Kt).tcbs Z.Cs (KtH H Kt).omega (KtH H Kt) U s := fun b hb => by
    obtain ⟨h1, h2, h3⟩ := E0.user b hb
    refine ⟨by rw [eT]; exact h1, fun hm => ?_, fun e he => ?_⟩
    · rcases newOm b hm with hm | ⟨-, q, hq, l1, l2⟩
      · exact h2 hm
      · rcases hU q hq b hb with h | h <;> omega
    · refine h3 e (he.imp (fun h => ?_) fun h => ?_)
      · exact (Aok.some_ne (by simp)).1 h
      · exact (Aok.some_ne (by simp)).1 h
  have jobj : ∀ p bytes, JointObjectA Z (KtH H Kt) p bytes →
      JointObjectA Z H p bytes ∨ (p ∈ Kt ∧ bytes = 4096) := by
    intro p bytes h
    rcases h with h | h | h | ⟨k, hk, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · rcases Heap.add_eq_some.1 hk with ⟨hn, rfl⟩ | ⟨-, hk'⟩
      · exact Or.inr ⟨hn, two12⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k, hk', rfl⟩)))
  have vs0 : VrOK H.omega H.frame H.scs H.scBits OS Z.V ∅ (L.ksb s) (utVsPtA st Pp Tb Lv s) →
      VrOK (KtH H Kt).omega (KtH H Kt).frame (KtH H Kt).scs (KtH H Kt).scBits OS Z.V ∅ (L.ksb s)
        (utVsPtA st Pp Tb Lv s) := fun R =>
    vrOK_monoPtA (X.vrOK hvf E0.ksw R) Set.subset_union_left
  exact
    { J with
      sys :=
        ⟨⟨X.heapOK E0.heap, bxi', X.osok E0.os, user', E0.vs, E0.ksw⟩, SysL.addKt X J.sys.sysl⟩
      tcbs := eT.trans J.tcbs
      scs := eS.trans J.scs
      sq := sq' _ _ J.sq
      ap :=
        { J.ap with
          sca := by rw [eS, eZ]; exact J.ap.sca
          vc := by rw [eT]; exact J.ap.vc
          vs := by rw [eT]; exact J.ap.vs
          ext := by rw [eT]; exact J.ap.ext }
      ko := X.ksOff J.ko
      userFr := J.userFr.keepA (fun _ _ => rfl) hg (fun _ _ _ g => g)
      ptH := J.ptH.monoH hg
      poolOff := PoolOff.addKt X J.poolOff
      objAlloc := fun p bytes hp u hu q b i d hc => by
        rcases jobj p bytes hp with h | ⟨hk, rfl⟩
        · exact J.objAlloc p bytes h u hu q b i d hc
        · rcases X.ut p hk u hu q b i d hc with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      scSize := by rw [eZ]; exact J.scSize
      setsInH :=
        ⟨J.setsInH.pages.monoH hg, fun p hp => by
          obtain ⟨q, z, hq, h1, h2⟩ := J.setsInH.roots p hp
          exact ⟨q, z, hg _ _ hq, h1, h2⟩⟩
      utIpc := ⟨fun p h => hg _ _ (J.utIpc.ntfn p h), fun p h => hg _ _ (J.utIpc.ep p h),
        fun p h => hg _ _ (J.utIpc.reply p h)⟩
      devFr := fun y hy p size rights mapped ept asid va hc k hk => by
        rcases Heap.add_eq_some.1 hk with ⟨hn, -⟩ | ⟨-, hk'⟩
        · exact absurd hn (hdev y hy p size rights mapped ept asid va hc)
        · exact J.devFr y hy p size rights mapped ept asid va hc k hk'
      ipcHeapCov :=
        ⟨fun p h => J.ipcHeapCov.ntfn p ((Aok.some_ne (by simp)).1 h),
          fun p h => J.ipcHeapCov.ep p ((Aok.some_ne (by simp)).1 h),
          fun p h => J.ipcHeapCov.reply p ((Aok.some_ne (by simp)).1 h)⟩
      zombieTcb := fun u hu p k h => by rw [eT]; exact J.zombieTcb u hu p k h
      vsOk := vs0 J.vsOk
      devUtOff :=
        { J.devUtOff with
          obj := fun u hu q b i hc p bytes hp => by
            rcases jobj p bytes hp with h | ⟨hk, rfl⟩
            · exact J.devUtOff.obj u hu q b i hc p bytes h
            · exact X.ut p hk u hu q b i true hc }
      capTy := fun u hu => (J.capTy u hu).monoH hg
      heapWin := fun p k hp => by
        rcases Heap.add_eq_some.1 hp with ⟨hn, rfl⟩ | ⟨-, hp'⟩
        · rw [two12]; exact hKw p hn
        · exact J.heapWin p k hp'
      symL := SymL.addKt X J.symL
      fhOK := fun t ht => (J.fhOK t ht).imp id fun ⟨ep, b0, b1, b2, b3, b4, h1, h2⟩ =>
        ⟨ep, b0, b1, b2, b3, b4, h1, hg _ _ h2⟩
      vfh := J.vfh
      curVcpuNone := J.curVcpuNone
      ipcSorted := J.ipcSorted
      activeReplyScs := J.activeReplyScs
      bufVs := J.bufVs
      j5 := h5
      j7 := h7 }

end

end Fl4ProofsA64.P3
