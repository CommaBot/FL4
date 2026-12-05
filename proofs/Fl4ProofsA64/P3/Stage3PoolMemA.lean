/-
P3 (aarch64, Stage 5, line pool, group B): **the memory side of the MakePool record** (caps + heap fields).

Takes `PoolCtxA` and the dropped record before (`Jd`, at `s`) and after (`J`, at `s1 = L.wr s (stA curW) TS_RESTART`) the
caller's restart write; `PoolMemOutA = UtAsmCapsOutA ∧ UtAsmHeapOutA` at the grown record `Zn`, heap `PoolH Hd frame 12`.

* `poolHeap_offA`, **`poolHeap_dropA`**: no heap object of the dropped record meets the pool block, so
  `Hd.drop (RegionD Hd frame.val (frame.val + 4096)) = Hd` (the export Group C takes as a hypothesis).

No named premise beyond `PoolCtxA`'s. New module.
-/
import Fl4ProofsA64.P3.Stage3PoolCoreA
import Fl4ProofsA64.P3.Stage3PoolHeapA
import Fl4ProofsA64.P3.Stage3PoolCapsA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4SpecA64 Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Zd Zn : XSetsA} {Hd : Heap} {OSd U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64}
  {κ : U64 → U64} {n : Nat} {ar : machine.Arch A} {nA : U64} {s s5 : S} {a : A} {σ σ1 σ' : State Unit}
  {m m' : McState} {parent dest : CslotPtr} {frame fi i base : U64}

/-- **The dropped heap is off the pool block** (`ObjAllocA` at the parent's slot + the dead drop). -/
theorem poolHeap_offA (hA : ObjAllocA (st := st) Zd Hd OSd s) (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base)
    (hx : cslotAddrA parent ∈ OSd) :
    ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val := fun q k hq =>
  ObjAllocA.disjoint_of_drop hA hx C.hcp C.dd (Or.inr (Or.inr (Or.inr ⟨k, hq, rfl⟩)))

/-- **`H.drop (RegionD Hd lo hi) = Hd`** for the pool block `[frame, frame + 4096)` (Group C's hypothesis). -/
theorem poolHeap_dropA {H : Heap} {frame : U64}
    (off : ∀ q k, H q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val) :
    H.drop (RegionD H frame.val (frame.val + 4096)) = H := by
  funext q
  by_cases hR : RegionD H frame.val (frame.val + 4096) q
  · cases hq : H q with
    | none => simp [Heap.drop, hR, hq]
    | some k =>
      exfalso
      unfold RegionD MeetsR at hR
      rw [hq] at hR
      simp only [Option.elim] at hR
      rcases off q k hq with h | h <;> omega
  · rw [Heap.drop_of_not hR]


/-- The ASID-table word's value. -/
theorem poolAtAF_valA {kb hi : U64} (hkw : kb.val + 788736 ≤ 2 ^ 64) (h : hi.val < 128) :
    (atAF kb hi).val = kb.val + 772352 + 8 * hi.val := by
  unfold atAF
  have e7 : (772352#u64 : U64).val = 772352 := rfl
  have em : (wa 772352#u64 (core.num.U64.wrapping_mul hi 8#u64)).val = 772352 + 8 * hi.val := by
    rw [wa_valP, e7, wm8_valA (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [wa_valP, em]
  have := Nat.mod_eq_of_lt (a := kb.val + (772352 + 8 * hi.val)) (b := 2 ^ 64) (by omega)
  omega

/-- A word of an object `[q, q + 2^z)` of the dropped heap is off the pool block and the ASID table, given the
object is off the block (`off`) and placed by `HeapKsOff`. -/
theorem poolWord_offA {Hd : Heap} {frame kb i q w : U64} {k : HKind}
    (off : ∀ q k, Hd q = some k → q.val + 2 ^ k.bits ≤ frame.val ∨ frame.val + 4096 ≤ q.val)
    (hq : Hd q = some k) (hkb : (∀ z, k ≠ .other z) ∨ ∃ z, k = .other z) (hK : HeapKsOff Hd kb)
    (hz : ∀ z, k = .other z → 4096 ≤ 2 ^ z)
    (hkw : kb.val + 788736 ≤ 2 ^ 64) (hi : i.val < 128) (h1 : q.val ≤ w.val) (h2 : w.val < q.val + 2 ^ k.bits) :
    ¬ (frame.val ≤ w.val ∧ w.val < frame.val + 4096) ∧ w ≠ atAF kb i := by
  have o := off q k hq
  refine ⟨fun h => by omega, fun e => ?_⟩
  have ev := poolAtAF_valA hkw hi
  rw [← e] at ev
  rcases hkb with hn | ⟨z, rfl⟩
  · have := hK.1 q k hq hn
    omega
  · have := hK.2 q z hq
    have := hz z rfl
    simp only [HKind.bits] at h2
    omega

/-- **The grown joint objects**: an old one, or the pool page. -/
theorem poolJoint_splitA {Z : XSetsA} {G' : MdbGhostA} {H : Heap} {frame q : U64} {bytes : Nat}
    (h : JointObjectA { Z with Pp := insert frame Z.Pp, G := G' } (PoolH H frame 12) q bytes) :
    JointObjectA Z H q bytes ∨ (q = frame ∧ bytes = 4096) := by
  rcases h with ⟨hb, hq⟩ | h | ⟨k, hk, hb⟩ | ⟨k, hk, hb⟩
  · rcases hq with hq | hq | hq | hq | hq
    · rcases hq with rfl | hq
      · exact Or.inr ⟨rfl, hb⟩
      · exact Or.inl (Or.inl ⟨hb, Or.inl hq⟩)
    · exact Or.inl (Or.inl ⟨hb, Or.inr (Or.inl hq)⟩)
    · exact Or.inl (Or.inl ⟨hb, Or.inr (Or.inr (Or.inl hq))⟩)
    · exact Or.inl (Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inl hq)))⟩)
    · exact Or.inl (Or.inl ⟨hb, Or.inr (Or.inr (Or.inr (Or.inr hq)))⟩)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨k, hk, hb⟩)))
  · rcases Heap.add_eq_some.1 hk with ⟨hq, rfl⟩ | ⟨-, hk⟩
    · exact Or.inr ⟨hq, by rw [hb]; rfl⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨k, hk, hb⟩)))


/-- **What MakePool's perform and the record supply** to the heap bundle (`PoolAsmHeapInA`): the group B content.
`Jd` is the dropped record at `s` (before the restart write), `J` at `s1 = L.wr s (stA curW) TS_RESTART`.
`free`, `kh`, `asid` are Group A's three spec facts (plain hypotheses). -/
theorem poolHeapInA {s1 : S} {σ0 : State Unit}
    (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base)
    (Jd : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ0 m')
    (J : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a σ1 m')
    (hs1 : s1 = L.wr s (stA (L.curW s)) sched.TS_RESTART) (hk : OSKeep st OSd s s1)
    (free : σ1.kheap (specPtr frame) = none)
    (kh : ∀ p, p ≠ specPtr frame → σ'.kheap p = σ1.kheap p ∨
      (∃ r cs cs', σ1.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')) ∨
      ∃ y y', σ1.kheap p = some (.tcb y) ∧ σ'.kheap p = some (.tcb y'))
    (asid : ∀ j q, σ'.archState.armAsidTable j = some (specPtr q) →
      q = frame ∨ σ1.archState.armAsidTable j = some (specPtr q)) :
    PoolAsmHeapInA st Zd Hd OSd OSd Bf s1 s5 σ1 σ' (cslotAddrA parent) (cslotAddrA dest) frame base fi i := by
  have hks1 : L.ksb s1 = L.ksb s := by rw [hs1]; exact L.ksb_wr _ _ _
  have hxO : cslotAddrA parent ∈ OSd := Jd.j5.2.1 _ (C.absP.isSlot Jd.j.1.place)
  have hvO : cslotAddrA dest ∈ OSd := Jd.j5.2.1 _ (C.absD.isSlot Jd.j.1.place)
  have hcp1 : capA st s1 (cslotAddrA parent) = .Untyped frame 12#u64 fi false := by rw [hk.capA hxO]; exact C.hcp
  have hcd1 : capA st s1 (cslotAddrA dest) = .Null := by rw [hk.capA hvO]; exact C.hcd
  have off := poolHeap_offA Jd.objAlloc C hxO
  have hH := J.sys.ent.heap
  have hkw : (L.ksb s).val + 788736 ≤ 2 ^ 64 := by rw [← hks1]; exact J.sys.ent.ksw
  have ko : HeapKsOff Hd (L.ksb s) := by rw [← hks1]; exact J.ko
  have hw1 : WritesIn st s1 s5 (fun b => W7.CapW Hd.tcbs {b | InOS OSd b} ∅ b ∨
      (frame.val ≤ b.val ∧ b.val < frame.val + 4096) ∨ b = atAF (L.ksb s) i) := by rw [hs1]; exact C.expo.w1
  -- a word of a footprint object that is kept by the step
  have kept : ∀ w, FootNA (L := L) Zd s1 w → ∀ q k, Hd q = some k →
      ((∀ z, k ≠ .other z) ∨ ∃ z, k = .other z) → (∀ z, k = .other z → 4096 ≤ 2 ^ z) → q.val ≤ w.val → w.val < q.val + 2 ^ k.bits →
      L.mem s5 w = L.mem s1 w := by
    intro w hb q k hq hkb hz h1 h2
    have al := FootNA.aligned J.j.1 (bxi_nodes J.sys.ent.bxi) J.toJEntA.scAl J.ap.vcAl w hb
    refine hw1.mem_eq al ?_
    rintro (hc | blk | e)
    · exact footN_offA J.toJEntA w hb hc
    · exact (poolWord_offA off hq hkb ko hz hkw C.hi h1 h2).1 blk
    · exact (poolWord_offA off hq hkb ko hz hkw C.hi h1 h2).2 e
  have frOff0 := poolFrOffA (G := Zd.G) Jd.sys.ent.os
    (Jd.j.1.cdt.tree.grow Jd.j5.2.1 (fun x hx hn => Jd.j5.2.2 x hx hn)) Jd.sys.sysl.sys.stz.1.2.1 hxO C.hcp C.hnc
  have e12 : (12#u64 : U64).val = 12 := rfl
  refine
    { off := off
      w := hw1.mono (fun b h => by
        rw [hks1]
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
      curT := by rw [J.tcbs]; exact J.sr.curT
      hi := C.hi
      vIn := hvO
      capV := C.expo.capD
      vcpuW := fun t ht => by
        have htH : Hd t = some .tcb := by
          have : t ∈ Hd.tcbs := by rw [J.tcbs]; exact ht
          exact this
        have f := hH.fits t _ htH
        simp only [HKind.bits] at f
        refine (kept _ (.tcb t _ ht (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) t .tcb htH (Or.inl fun z h => by cases h) (fun z h => by cases h)
          ?_ ?_)
        · rw [wa_valP]; simp only [show (3664#u64 : U64).val = 3664 from rfl]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [wa_valP]; simp only [show (3664#u64 : U64).val = 3664 from rfl, HKind.bits]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      vcw := fun y hy => by
        obtain ⟨q, z, hq, g1, g2⟩ := J.setsInH.pages y (Or.inr hy)
        have f := hH.fits q _ hq
        simp only [HKind.bits] at f
        have ev : (wa y 24#u64).val = y.val + 24 := by
          rw [wa_valP, show (24#u64 : U64).val = 24 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        exact kept _ (.vcpu y _ hy (Or.inr rfl)) q _ hq (Or.inr ⟨z, rfl⟩) (fun z' h => by cases h; omega) (by omega) (by simp only [HKind.bits]; omega)
      src := hxO
      cap := hcp1
      cap' := C.expo.capP
      dst := hcd1
      src' := hxO
      slots := fun u hu => by
        by_cases ux : u = cslotAddrA parent
        · subst ux; exact Or.inr (Or.inl ⟨rfl, C.expo.capP⟩)
        · by_cases uv : u = cslotAddrA dest
          · subst uv; exact Or.inr (Or.inr ⟨rfl, C.expo.capD⟩)
          · exact Or.inl ⟨hu, ux, uv, by rw [C.expo.capK u hu ux uv, hk.capA hu]⟩
      sub := fun _ h => h
      revK := fun y hy hyd hnn => by
        have hn0 : capA st s (y) ≠ .Null := by rw [← hk.capA hy]; exact hnn
        rw [C.expo.revK y hy hyd hn0]
        exact (revA_congr (hk y hy).2.2.2).symm
      kept := fun u hu ux hn => by
        by_cases uv : u = cslotAddrA dest
        · subst uv; exact absurd hcd1 hn
        · exact ⟨hu, by rw [C.expo.capK u hu ux uv, hk.capA hu]⟩
      frOff := fun y hy q sz r d a1 a2 a3 a4 bits hc hb => by
        rcases frOff0 y hy q sz r d a1 a2 a3 a4 bits (by rw [← hk.capA hy]; exact hc) hb with g | g
        · exact Or.inl g
        · exact Or.inr (by rw [e12] at g; norm_num at g; omega)
      free := free
      kh := kh
      asid := asid }


/-- **The cap-split fields** of the record after MakePool (`PoolSlotsA` + the eight `poolRt_*A` lemmas). -/
theorem poolRt_asmCapsA {s1 : S} {σ0 : State Unit} {G' : MdbGhostA}
    (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' { Zd with Pp := insert frame Zd.Pp, G := G' } m m' parent dest frame fi i base)
    (Jd : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ0 m')
    (J : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a σ1 m')
    (K : PoolAsmHeapInA st Zd Hd OSd OSd Bf s1 s5 σ1 σ' (cslotAddrA parent) (cslotAddrA dest) frame base fi i)
    (hk : OSKeep st OSd s s1) :
    UtAsmCapsOutA st { Zd with Pp := insert frame Zd.Pp, G := G' } (PoolH Hd frame 12) OSd ia ie s5 := by
  have mono := poolHeapA_mono K
  have hxO := K.src
  have hdis : ∀ p bytes, JointObjectA Zd Hd p bytes → p.val + bytes ≤ frame.val ∨ frame.val + 4096 ≤ p.val :=
    fun p bytes hp => ObjAllocA.disjoint_of_drop Jd.objAlloc hxO C.hcp C.dd hp
  have nb : ∀ c, L.nodeBase s5 c = L.nodeBase s1 c := fun c => by unfold LawfulStore.nodeBase; rw [K.w.1]
  have e12 : (12#u64 : U64).val = 12 := rfl
  exact
    { utBlk := poolRt_utBlkA J.utBlk K.slots
      zombieBnd := poolRt_zombieBndA J.zombieBnd K.slots
      zombieTcb := poolRt_zombieTcbA J.zombieTcb K.slots (fun t ht => mono t .tcb ht)
      zombieNoVcpu := poolRt_zombieNoVcpuA J.zombieNoVcpu J.zombieTcb K.slots
        (fun t ht => K.vcpuW t (by rw [← J.tcbs]; exact ht))
      capTy := poolRt_capTyA J.capTy K.slots mono
      devUtOff := poolRt_devUtOffA J.devUtOff K.slots K.src K.cap
        (fun q bytes h => poolJoint_splitA h)
        (fun lo hi h => by
          unfold RegionOffNodes at h ⊢
          simp only [nb, K.w.1]
          exact h)
      idleAnchor := poolRt_idleAnchorA J.idleAnchor K.slots K.src K.cap
      objAlloc := poolRt_objAllocA J.objAlloc K.slots K.src K.cap
        (fun q bytes h => by
          rcases poolJoint_splitA h with old | e
          · exact Or.inl ⟨old, hdis q bytes old⟩
          · exact Or.inr e)
        (fun u hu hux q b f d e => by
          have e' : capA st s u = .Untyped q b f d := (hk.capA hu).symm.trans e
          have nd : ∀ G par, TreeA st OSd G par s → ∀ y, ¬ Fl4Proofs.P3.Mdb.Desc par y (cslotAddrA parent) :=
            fun G par h => cdt.ensure_no_children.noDesc Jd.sys.ent.os h hxO C.hcp
              (Jd.sys.sysl.sys.stz.1.2.1 _ hxO (by rw [C.hcp]; rfl)) C.hnc
          rcases pool_utOther Jd.sys.sysl.sys hxO C.hcp nd hu hux e' with g | g
          · exact Or.inl (by rw [e12] at g; norm_num at g; omega)
          · exact Or.inr (by rw [e12] at g; norm_num at g; omega)) }


/-- **Group B's output**: the caps fields and the table/heap fields at the grown record. -/
def PoolMemOutA (st : machine.Store S) [L : LawfulStore st] (Zn : XSetsA) (H' : Heap) (OS : Set U64) (ia ie : Nat)
    (N E Rp : Set U64) (Bf : Set (U64 × Fl4SpecA64.Word)) (stack : U64 → List U64) (s' : S) (σ' : State Unit)
    (m' : McState) : Prop :=
  UtAsmCapsOutA st Zn H' OS ia ie s' ∧ UtAsmHeapOutA st Zn H' OS N E Rp Bf stack s' σ' m'

/-- **Group B's theorem** (statement in `WS/handoff/a64p5-pool-b-notes.md`). -/
theorem poolMemA {s1 : S} {σ0 : State Unit}
    (C : PoolCtxA st AR Zd Hd OSd s s5 a σ1 σ' Zn m m' parent dest frame fi i base)
    (Jd : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s a σ0 m')
    (J : JStage3A st AR Zd Hd OSd U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s1 a σ1 m')
    (hs1 : s1 = L.wr s (stA (L.curW s)) sched.TS_RESTART) (hk : OSKeep st OSd s s1)
    (free : σ1.kheap (specPtr frame) = none)
    (kh : ∀ p, p ≠ specPtr frame → σ'.kheap p = σ1.kheap p ∨
      (∃ r cs cs', σ1.kheap p = some (.cnode r cs) ∧ σ'.kheap p = some (.cnode r cs')) ∨
      ∃ y y', σ1.kheap p = some (.tcb y) ∧ σ'.kheap p = some (.tcb y'))
    (asid : ∀ j q, σ'.archState.armAsidTable j = some (specPtr q) →
      q = frame ∨ σ1.archState.armAsidTable j = some (specPtr q)) :
    PoolMemOutA st Zn (PoolH Hd frame 12) OSd ia ie N E Rp Bf stack s5 σ' m' := by
  obtain ⟨G', hG⟩ : ∃ G', G' = Zn.G := ⟨_, rfl⟩
  have e : Zn = { Zd with Pp := insert frame Zd.Pp, G := G' } := by rw [hG]; exact C.zn
  clear hG
  subst e
  have K := poolHeapInA C Jd J hs1 hk free kh asid
  exact ⟨poolRt_asmCapsA C Jd J K hk, poolRt_asmHeapA K J⟩

end

end

end Fl4ProofsA64.P3
