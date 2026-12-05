/-
P3 (aarch64, A64-P3 Stage 4, tcbdom): **`DomainScheduleConfigure` and `DomainScheduleSetStart` at record level.**

Both arms rewrite spec domain-schedule fields (`domainList`, `domainStartIndex`, `domainIndex`, `domainTime`), so
`QKeepA` (with its `dom : DomKeepA` field) is false across them. The step is taken over `QKeepN`
(`JStage3A.of_schedWrD`), with `NdOKA` re-proved at the new state:

* `JStage3A.of_domStepA`: the record across a step that keeps the spec heap and may move the domain-schedule fields
  (`MFrDA` frame; the caller gives the scheduler relation, the spec invariants and `NdOKA` at the new state).
* `NdOKA.configureA`, `NdOKA.setStartA`: `NdOKA` after the table-entry write and after the start / position writes.
* `YieldQueueRelA.domSpecA`: the scheduler relations do not read `domainList` / `domainStartIndex`.
* `JSyscallA.domConfigureA`, `JSyscallA.domSetStartA`: `decode_invocation` of the two labels on the Domain cap at a
  syscall entry (the caller's `Restart`, then the schedule words, then `of_domStepA`).

Named premises: [P] `ArchTotal`, `MaxSpi`, `ArchPlat`, `A64FrameMasks` (through `decodeFinA`). Only the accepted decodes
are lifted. New module.
-/
import Fl4ProofsA64.P3.Stage3LiftDomainA
import Fl4ProofsA64.P3.Stage3LiftBodyA
import Fl4ProofsA64.P3.Stage3KEntrySchedA
import Fl4ProofsA64.P3.DelNtfnRecA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P3 Fl4ProofsA64.P3.Endp
  Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Sched Fl4SpecA64 Fl4Spec

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}

/-! ## Kernel-state words -/

/-- A write of the kernel-state word at offset `o`. -/
abbrev domWrA (s : S) (o v : U64) : S := L.wr s (wa (L.ksb s) o) v

theorem domKsOffA {k o : U64} (fit : k.val + ksSizeA ≤ 2 ^ 64) (h : o.val < 224) :
    (wa k o).val = k.val + o.val := by
  unfold ksSizeA at fit
  rw [wa_valm]
  omega

theorem domWrA_ksb (s : S) (o v : U64) : L.ksb (domWrA (st := st) s o v) = L.ksb s := L.ksb_wr _ _ _

theorem domWrA_cpu (s : S) (o v : U64) : L.cpu (domWrA (st := st) s o v) = L.cpu s := L.cpu_wr _ _ _

/-- A kernel-state word after a write of another (or the same) kernel-state word. -/
theorem domWrA_mem {s : S} (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb s).val % 8 = 0) {o v p : U64}
    (ho : o.val < 224) (ho8 : o.val % 8 = 0) (hp : p.val < 224) (hp8 : p.val % 8 = 0) :
    L.mem (domWrA (st := st) s o v) (wa (L.ksb (domWrA (st := st) s o v)) p) =
      if o = p then v else L.mem s (wa (L.ksb s) p) := by
  rw [domWrA_ksb]
  have vo := domKsOffA fit ho
  have vp := domKsOffA fit hp
  have ao : Aligned (wa (L.ksb s) o) := by unfold Aligned; rw [vo]; omega
  have ap : Aligned (wa (L.ksb s) p) := by unfold Aligned; rw [vp]; omega
  by_cases e : o = p
  · subst p
    rw [if_pos rfl]
    exact L.mem_wr_same ao
  · rw [if_neg e]
    exact L.mem_wr_ne ao ap (by rw [vo, vp]; intro h; exact e (UScalar.eq_of_val_eq (by omega)))

/-- The four table words read by `dom_sched_duration` / `dom_sched_domain` (the two entries of the table). -/
theorem domReadWordsA (x : S) :
    sched.dom_sched_duration st x 0#u64 = ok (L.mem x (wa (L.ksb x) 200#u64)) ∧
    sched.dom_sched_domain st x 0#u64 = ok (L.mem x (wa (L.ksb x) 192#u64)) ∧
    sched.dom_sched_duration st x 1#u64 = ok (L.mem x (wa (L.ksb x) 216#u64)) ∧
    sched.dom_sched_domain st x 1#u64 = ok (L.mem x (wa (L.ksb x) 208#u64)) := by
  have table : layout.ks.DOM_SCHEDULE = ok 192#u64 := by
    unfold layout.ks.DOM_SCHEDULE layout.WORD
    rfl
  have get (off : U64) : obj.ks_get st x off = ok (L.mem x (wa (L.ksb x) off)) :=
    eq_of_spec_fd (obj.ks_get.spec x off)
  have o00 : wa 192#u64 (core.num.U64.wrapping_mul 0#u64 16#u64) = 192#u64 := by decide
  have o01 : wa (192#u64 : U64) 8#u64 = 200#u64 := by decide
  have o10 : wa 192#u64 (core.num.U64.wrapping_mul 1#u64 16#u64) = 208#u64 := by decide
  have o11 : wa (208#u64 : U64) 8#u64 = 216#u64 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [sched.dom_sched_duration, sched.dom_sched_domain, table, lift, bind_ok, get, o00, o01, o10, o11]

/-- The next-domain prefix writes leave the table words alone. -/
theorem domPrefixKeepA {x : S} (fit : (L.ksb x).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb x).val % 8 = 0)
    (cpu : (L.cpu x).val < 128) (j : U64) {p : U64} (lo : 192 ≤ p.val) (hi : p.val < 224) (p8 : p.val % 8 = 0) :
    L.mem (nextDomainPrefixA (st := st) x j) (wa (L.ksb (nextDomainPrefixA (st := st) x j)) p) =
      L.mem x (wa (L.ksb x) p) := by
  have kb : L.ksb (nextDomainPrefixA (st := st) x j) = L.ksb x := by
    show L.ksb (L.wr _ _ _) = L.ksb x
    rw [L.ksb_wr]
    show L.ksb (L.wr _ _ _) = L.ksb x
    rw [L.ksb_wr]
    exact L.ksb_wr _ _ _
  rw [kb]
  have vp := domKsOffA fit hi
  generalize hb : wa (L.ksb x) p = b at vp ⊢
  have ba : b.val % 8 = 0 := by rw [vp]; omega
  have blo : (L.ksb x).val + 192 ≤ b.val := by omega
  have bhi : b.val < (L.ksb x).val + 224 := by omega
  have v24 := domKsOffA (o := layout.ks.DOM_SCHED_IDX) fit (by simp [layout.ks.DOM_SCHED_IDX])
  have v40 := domKsOffA (o := layout.ks.WORK_UNITS) fit (by simp [layout.ks.WORK_UNITS])
  have e24 : (layout.ks.DOM_SCHED_IDX).val = 24 := by simp [layout.ks.DOM_SCHED_IDX]
  have e40 : (layout.ks.WORK_UNITS).val = 40 := by simp [layout.ks.WORK_UNITS]
  have vn := nodeAt_valSc (s := x) (c := L.cpu x) (o := layout.node.REPROGRAM) fit cpu
    (by simp [layout.node.REPROGRAM])
  have er : (layout.node.REPROGRAM).val = 56 := by simp [layout.node.REPROGRAM]
  have unf : nextDomainPrefixA (st := st) x j =
      L.wr (L.wr (L.wr x (wa (L.ksb x) layout.ks.DOM_SCHED_IDX) j)
        (L.nodeA (L.wr x (wa (L.ksb x) layout.ks.DOM_SCHED_IDX) j) layout.node.REPROGRAM) 1#u64)
        (wa (L.ksb (L.wr (L.wr x (wa (L.ksb x) layout.ks.DOM_SCHED_IDX) j)
          (L.nodeA (L.wr x (wa (L.ksb x) layout.ks.DOM_SCHED_IDX) j) layout.node.REPROGRAM) 1#u64))
          layout.ks.WORK_UNITS) 0#u64 := rfl
  rw [unf]
  simp only [LawfulStore.nodeA, L.cpu_wr, L.ksb_wr, nodeAt_of_ksb (L.ksb_wr _ _ _)]
  rw [L.mem_wr_ne, L.mem_wr_ne, L.mem_wr_ne]
  all_goals first
    | (unfold Aligned; omega)
    | omega

/-! ## `NdOKA` after the schedule writes -/

private theorem domTwoA : (layout.NUM_DOMAIN_SCHEDULES).val = 2 := by
  simp [layout.NUM_DOMAIN_SCHEDULES, fl4_abi.config.NUM_DOMAIN_SCHEDULES]

private theorem domIdxCasesA {i : U64} (hi : i < layout.NUM_DOMAIN_SCHEDULES) : i = 0#u64 ∨ i = 1#u64 := by
  have h2 := domTwoA
  have : i.val = 0 ∨ i.val = 1 := by
    have : i.val < layout.NUM_DOMAIN_SCHEDULES.val := hi
    omega
  rcases this with e | e
  · exact Or.inl (UScalar.eq_of_val_eq (by simp [e]))
  · exact Or.inr (UScalar.eq_of_val_eq (by simp [e]))

/-- `NdOKA` after `set_dom_sched` of entry 0 to the (zero) domain and a duration of at most `maxDomainDuration`. -/
theorem Sched.NdOKA.configureA {s : S} {σ : State Unit} (H : NdOKA (st := st) s σ)
    (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb s).val % 8 = 0) (cpu : (L.cpu s).val < 128)
    {dur : U64} (hmax : dur.val < 2 ^ 56) :
    NdOKA (st := st) (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)
      { σ with domainList := σ.domainList.set 0 (0, ucast domainDurationLen dur.bv) } := by
  have fit1 : (L.ksb (domWrA (st := st) s 192#u64 0#u64)).val + ksSizeA ≤ 2 ^ 64 := by rw [domWrA_ksb]; exact fit
  have al1 : (L.ksb (domWrA (st := st) s 192#u64 0#u64)).val % 8 = 0 := by rw [domWrA_ksb]; exact al
  have word (p : U64) (hp : p.val < 224) (hp8 : p.val % 8 = 0) :
      L.mem (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)
        (wa (L.ksb (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)) p) =
        if 200#u64 = p then dur else if 192#u64 = p then 0#u64 else L.mem s (wa (L.ksb s) p) := by
    rw [domWrA_mem fit1 al1 (by decide) (by decide) hp hp8,
      domWrA_mem fit al (by decide) (by decide) hp hp8]
  have other (p : U64) (hp : p.val < 224) (hp8 : p.val % 8 = 0) (n1 : 192#u64 ≠ p) (n2 : 200#u64 ≠ p) :
      L.mem (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)
        (wa (L.ksb (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)) p) =
        L.mem s (wa (L.ksb s) p) := by
    rw [word p hp hp8, if_neg n2, if_neg n1]
  have kb : L.ksb (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur) = L.ksb s := by
    simp only [domWrA_ksb]
  have cp : L.cpu (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur) = L.cpu s := by
    simp only [domWrA_cpu]
  have fit2 : (L.ksb (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)).val + ksSizeA ≤
      2 ^ 64 := by rw [kb]; exact fit
  have al2 : (L.ksb (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)).val % 8 = 0 := by
    rw [kb]; exact al
  have cpu2 : (L.cpu (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)).val < 128 := by
    rw [cp]; exact cpu
  have a24 : layout.ks.DOM_SCHED_IDX = 24#u64 := by unfold layout.ks.DOM_SCHED_IDX; rfl
  have a32 : layout.ks.DOM_SCHED_START = 32#u64 := by unfold layout.ks.DOM_SCHED_START; rfl
  have idx : domIndexWordA (st := st) (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur) =
      domIndexWordA (st := st) s := by
    unfold domIndexWordA; rw [a24]; exact other _ (by decide) (by decide) (by decide) (by decide)
  have start : domStartWordA (st := st) (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur) =
      domStartWordA (st := st) s := by
    unfold domStartWordA; rw [a32]; exact other _ (by decide) (by decide) (by decide) (by decide)
  have len2 : σ.domainList.length = 2 := H.len.trans domTwoA
  have bv0 : (0#u64 : U64).bv = ucast 64 (0 : Domain) := by decide
  have bvd : dur.bv = ucast 64 (ucast domainDurationLen dur.bv) := by
    have hl : domainDurationLen = 56 := rfl
    apply BitVec.eq_of_toNat_eq
    show dur.val = ((dur.bv.setWidth domainDurationLen).setWidth 64).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hl]
    have e : dur.bv.toNat = dur.val := rfl
    rw [e, Nat.mod_eq_of_lt hmax, Nat.mod_eq_of_lt (by omega)]
  refine
    { index := by rw [idx]; exact H.index
      start := by rw [start]; exact H.start
      table := fun i hi => ?_
      startBound := by rw [start]; exact H.startBound
      dom := domain_list_set_zeroA H.dom 0 _
      len := by
        show (σ.domainList.set 0 _).length = _
        rw [List.length_set]; exact H.len
      nodes := by rw [other 0#u64 (by decide) (by decide) (by decide) (by decide)]; exact H.nodes
      kroot := by
        rw [krA_eq48A, other 48#u64 (by decide) (by decide) (by decide) (by decide), ← krA_eq48A]
        exact H.kroot }
  have R := domReadWordsA (st := st)
    (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur)
  have P (j : U64) := domReadWordsA (st := st) (nextDomainPrefixA (st := st)
    (domWrA (st := st) (domWrA (st := st) s 192#u64 0#u64) 200#u64 dur) j)
  have K (j p : U64) (lo : 192 ≤ p.val) (h : p.val < 224) (p8 : p.val % 8 = 0) :=
    domPrefixKeepA (st := st) fit2 al2 cpu2 j lo h p8
  rcases domIdxCasesA hi with rfl | rfl
  · have w192 := word 192#u64 (by decide) (by decide)
    have w200 := word 200#u64 (by decide) (by decide)
    rw [if_neg (by decide), if_pos rfl] at w192
    rw [if_pos rfl] at w200
    refine ⟨(0, ucast domainDurationLen dur.bv), 0#u64, dur, ?_, bv0, bvd, ?_, ?_, ?_⟩
    · show (σ.domainList.set 0 _)[0]? = _
      rw [List.getElem?_set_self (by omega)]
    · rw [R.1, w200]
    · rw [(P _).2.1, K _ 192#u64 (by decide) (by decide) (by decide), w192]
    · rw [(P _).1, K _ 200#u64 (by decide) (by decide) (by decide), w200]
  · obtain ⟨p, d, w, hp, hd, hw, r1, r2, r3⟩ := H.table 1#u64 hi
    have w208 := other 208#u64 (by decide) (by decide) (by decide) (by decide)
    have w216 := other 216#u64 (by decide) (by decide) (by decide) (by decide)
    have O := domReadWordsA (st := st) s
    have Q := domReadWordsA (st := st) (nextDomainPrefixA (st := st) s 1#u64)
    refine ⟨p, d, w, ?_, hd, hw, ?_, ?_, ?_⟩
    · show (σ.domainList.set 0 _)[1]? = _
      rw [List.getElem?_set_ne (by omega)]
      exact hp
    · rw [R.2.2.1, w216, ← O.2.2.1]; exact r1
    · rw [(P _).2.2.2, K _ 208#u64 (by decide) (by decide) (by decide), w208,
        ← domPrefixKeepA (st := st) fit al cpu 1#u64 (p := 208#u64) (by decide) (by decide) (by decide), ← Q.2.2.2]
      exact r2
    · rw [(P _).2.2.1, K _ 216#u64 (by decide) (by decide) (by decide), w216,
        ← domPrefixKeepA (st := st) fit al cpu 1#u64 (p := 216#u64) (by decide) (by decide) (by decide), ← Q.2.2.1]
      exact r3

/-- `NdOKA` after the three `DomainScheduleSetStart` writes: the start word is `idx`, `DOMAIN_TIME` and the position
are 0; the table is as before. -/
theorem Sched.NdOKA.setStartA {s : S} {σ : State Unit} (H : NdOKA (st := st) s σ)
    (fit : (L.ksb s).val + ksSizeA ≤ 2 ^ 64) (al : (L.ksb s).val % 8 = 0) (cpu : (L.cpu s).val < 128)
    {idx : U64} (hidx : idx < layout.NUM_DOMAIN_SCHEDULES) :
    NdOKA (st := st) (domWrA (st := st) (domWrA (st := st) (domWrA (st := st) s 32#u64 idx) 16#u64 0#u64) 24#u64 0#u64)
      { σ with domainStartIndex := idx.val, domainTime := 0, domainIndex := 0 } := by
  have fit1 : (L.ksb (domWrA (st := st) s 32#u64 idx)).val + ksSizeA ≤ 2 ^ 64 := by rw [domWrA_ksb]; exact fit
  have al1 : (L.ksb (domWrA (st := st) s 32#u64 idx)).val % 8 = 0 := by rw [domWrA_ksb]; exact al
  have fit2 : (L.ksb (domWrA (st := st) (domWrA (st := st) s 32#u64 idx) 16#u64 0#u64)).val + ksSizeA ≤ 2 ^ 64 := by
    rw [domWrA_ksb]; exact fit1
  have al2 : (L.ksb (domWrA (st := st) (domWrA (st := st) s 32#u64 idx) 16#u64 0#u64)).val % 8 = 0 := by
    rw [domWrA_ksb]; exact al1
  generalize hs3 : domWrA (st := st) (domWrA (st := st) (domWrA (st := st) s 32#u64 idx) 16#u64 0#u64) 24#u64 0#u64 =
    s3
  have word (p : U64) (hp : p.val < 224) (hp8 : p.val % 8 = 0) :
      L.mem s3 (wa (L.ksb s3) p) =
        if 24#u64 = p then 0#u64 else if 16#u64 = p then 0#u64 else if 32#u64 = p then idx
          else L.mem s (wa (L.ksb s) p) := by
    rw [← hs3, domWrA_mem fit2 al2 (by decide) (by decide) hp hp8,
      domWrA_mem fit1 al1 (by decide) (by decide) hp hp8, domWrA_mem fit al (by decide) (by decide) hp hp8]
  have other (p : U64) (hp : p.val < 224) (hp8 : p.val % 8 = 0) (n1 : 32#u64 ≠ p) (n2 : 16#u64 ≠ p)
      (n3 : 24#u64 ≠ p) : L.mem s3 (wa (L.ksb s3) p) = L.mem s (wa (L.ksb s) p) := by
    rw [word p hp hp8, if_neg n3, if_neg n2, if_neg n1]
  have kb : L.ksb s3 = L.ksb s := by rw [← hs3]; simp only [domWrA_ksb]
  have cp : L.cpu s3 = L.cpu s := by rw [← hs3]; simp only [domWrA_cpu]
  have fit3 : (L.ksb s3).val + ksSizeA ≤ 2 ^ 64 := by rw [kb]; exact fit
  have al3 : (L.ksb s3).val % 8 = 0 := by rw [kb]; exact al
  have cpu3 : (L.cpu s3).val < 128 := by rw [cp]; exact cpu
  have a24 : layout.ks.DOM_SCHED_IDX = 24#u64 := by unfold layout.ks.DOM_SCHED_IDX; rfl
  have a32 : layout.ks.DOM_SCHED_START = 32#u64 := by unfold layout.ks.DOM_SCHED_START; rfl
  have idxW : domIndexWordA (st := st) s3 = 0#u64 := by
    unfold domIndexWordA; rw [a24, word _ (by decide) (by decide), if_pos rfl]
  have start : domStartWordA (st := st) s3 = idx := by
    unfold domStartWordA
    rw [a32, word _ (by decide) (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
  refine
    { index := by rw [idxW]; rfl
      start := by rw [start]
      table := fun i hi => ?_
      startBound := by rw [start]; exact hidx
      dom := H.dom
      len := H.len
      nodes := by rw [other 0#u64 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact H.nodes
      kroot := by
        rw [krA_eq48A, other 48#u64 (by decide) (by decide) (by decide) (by decide) (by decide), ← krA_eq48A]
        exact H.kroot }
  obtain ⟨p, d, w, hp, hd, hw, r1, r2, r3⟩ := H.table i hi
  have R := domReadWordsA (st := st) s3
  have O := domReadWordsA (st := st) s
  have P := domReadWordsA (st := st) (nextDomainPrefixA (st := st) s3 i)
  have Q := domReadWordsA (st := st) (nextDomainPrefixA (st := st) s i)
  have same (q : U64) (lo : 192 ≤ q.val) (h : q.val < 224) (q8 : q.val % 8 = 0) :
      L.mem s3 (wa (L.ksb s3) q) = L.mem s (wa (L.ksb s) q) :=
    other q h q8 (fun e => by subst e; simp at lo) (fun e => by subst e; simp at lo)
      (fun e => by subst e; simp at lo)
  have pre (q : U64) (lo : 192 ≤ q.val) (h : q.val < 224) (q8 : q.val % 8 = 0) :
      L.mem (nextDomainPrefixA (st := st) s3 i) (wa (L.ksb (nextDomainPrefixA (st := st) s3 i)) q) =
        L.mem (nextDomainPrefixA (st := st) s i) (wa (L.ksb (nextDomainPrefixA (st := st) s i)) q) := by
    rw [domPrefixKeepA fit3 al3 cpu3 i lo h q8, domPrefixKeepA fit al cpu i lo h q8, same q lo h q8]
  refine ⟨p, d, w, hp, hd, hw, ?_, ?_, ?_⟩
  all_goals rcases domIdxCasesA hi with rfl | rfl
  · rw [R.1, same _ (by decide) (by decide) (by decide), ← O.1]; exact r1
  · rw [R.2.2.1, same _ (by decide) (by decide) (by decide), ← O.2.2.1]; exact r1
  · rw [P.2.1, pre _ (by decide) (by decide) (by decide), ← Q.2.1]; exact r2
  · rw [P.2.2.2, pre _ (by decide) (by decide) (by decide), ← Q.2.2.2]; exact r2
  · rw [P.1, pre _ (by decide) (by decide) (by decide), ← Q.1]; exact r3
  · rw [P.2.2.1, pre _ (by decide) (by decide) (by decide), ← Q.2.2.1]; exact r3

/-! ## The scheduler relations and the spec invariants across the schedule fields -/

/-- The scheduler relations read neither `domainList` nor `domainStartIndex`. -/
theorem Sched.YieldQueueRelA.domSpecA {Z : XSetsA} {m : McState} {κ : U64 → U64} {s : S} {σ : State Unit}
    (E : YieldQueueRelA (st := st) Z m κ s σ) (l : List (Domain × DomainDuration)) (start : Nat) :
    YieldQueueRelA (st := st) Z m κ s { σ with domainList := l, domainStartIndex := start } := by
  have R := E.sched.stableR (σ' := { σ with domainList := l, domainStartIndex := start }) (W := fun _ => False)
    (WritesIn.refl _ _) (fun _ h => h.elim)
    ⟨{ SFixA.refl σ with }, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x h => ⟨x, h, rfl, rfl, rfl⟩,
      fun _ _ _ _ => rfl, fun _ x h => ⟨x, h⟩, fun _ x h => ⟨x, h, rfl⟩⟩ E.sched.run E.sched.rd
  exact ⟨R, E.states, E.mcp, { E.links with }⟩

/-! ## The record across a domain-schedule step -/

variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {nA : U64} {s s' : S} {a : A} {σ σ' : State Unit} {m : McState}
  {ar : machine.Arch A}

set_option maxHeartbeats 2000000 in
/-- **The record across a step that may move the domain-schedule fields** (module docstring): the spec heap is kept,
the write set is the scheduler words and `DomW`, and `NdOKA` is given at the new state. -/
theorem JStage3A.of_domStepA
    (J : JStage3A st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar nA)) s a σ m)
    {Q : U64 → U64 → List U64}
    (FD : MFrDA (st := st) Z m s s' σ σ') (hk : σ'.kheap = σ.kheap) (HS : SpecSchedA σ σ')
    (hum : σ'.machineState.underlyingMemory = σ.machineState.underlyingMemory)
    (hidle : σ'.idleThread = σ.idleThread) (htime : σ.curTime ≤ σ'.curTime)
    (blk : BlkOK st H.tcbs Z.Cs H.omega H H.frame H.replies H.scs H.ntfns H.scBits Ac s')
    (sysl : SysL st H Z.Cs OS ia ie s') (symL : SymL st H Z.Cs s')
    (userOK : Fl4ProofsA64.P1.UserOK st H.tcbs Z.Cs H.omega H U s')
    (Y : YieldQueueRelA (st := st) { Z with Q := Q } m κ s' σ')
    (sinv : SInvXA σ' m n) (schedValid : SchedValidA σ') (hdom : NdOKA (st := st) s' σ') :
    JStage3A st AR { Z with Q := Q } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
      (J7A st (J7R2A st ar nA)) s' a σ' m := by
  have w : WritesIn st s s' (fun b => SchedStepWA (st := st) Z m σ s b ∨ DomW (L.ksb s) b) :=
    FD.wr.mono fun _ h => h.elim (fun h => Or.inl (schedStepW_mwr h)) Or.inr
  have N1 := J.sr.toSchedSRN
  have kb : L.ksb s' = L.ksb s := FD.wr.1
  have SSz : SSzA σ σ' := SSzA.of_kheap hk
  have tw : ∀ t ∈ Z.T, ∀ K : U64, K.val < 4096 → K.val % 8 = 0 →
      (K.val ≠ 3464 ∧ K.val ≠ 3480 ∧ K.val ≠ 3488 ∧ K.val ≠ 3592) → L.mem s' (wa t K) = L.mem s (wa t K) :=
    fun t ht K h1 h2 h3 => FD.wr.mem_eq (field_aligned (N1.core.tcbs t ht) h1 h2)
      (fun h => h.elim (tcbK_offMWrA N1 ht h1 h3) (tcbK_domSA N1 ht h1))
  have sq : SchedQueuesInv st H.tcbs Z.Cs H.omega H s' Q Z.R := by
    obtain ⟨Q0, R0, h⟩ := blk.1
    exact SchedQueuesInv.reQA h (by rw [J.tcbs]; exact Y.sched.core)
  have poolOff : PoolOff st H Z.Cs OS s' := fun i => by
    have h0 := J.poolOff i
    rw [vspace.asid_table.eq] at h0 ⊢
    have v := AtOff.v i
    have hks : (L.ksb s).val + 788736 ≤ 2 ^ 64 := J.sys.ent.ksw
    have ev : (wa (L.ksb s) (AtOff i)).val = (L.ksb s).val + (AtOff i).val := by
      rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
    have e : L.mem s' (wa (L.ksb s') (AtOff i)) = L.mem s (wa (L.ksb s) (AtOff i)) := by
      rw [kb]
      refine w.mem_eq ?_ (fun h => h.elim (J.asid_offStepA (by omega) (by omega)) (asid_domA (by omega)))
      have h32 := J.j.1.ksbAl
      show (wa (L.ksb s) (AtOff i)).val % 8 = 0
      omega
    rw [e]
    refine (WP.spec_ok _).2 fun hne asid => ?_
    have q := (WP.spec_ok _).1 h0 hne asid
    exact ⟨q.al, q.om, q.sg, q.os, RegionOffNodes.ksb kb q.ks⟩
  have hP := J.iplaced
  have ep : EpStateRel Z.T E Rp Bf (L.mem s') σ' :=
    J.ep.frame hP.e (fun b ha hb => FD.wr.mem_eq ha fun h =>
      h.elim (endpFootOffWrite N1 J.ipcPlace hb) (efoot_domA N1 J.ipcPlace hb))
      (epFrameOfMcsA (st := st) (s' := s) N1 J.ipcPlace (MFrA.ofParts (WritesIn.refl _ _) FD.keep FD.sz) hum).2
  have kv : Notif.KView σ σ' := by
    refine ⟨fun p x hx => by rw [hk]; exact hx, fun p x hx => ⟨x, by rw [hk]; exact hx, rfl, rfl, rfl⟩⟩
  have ntfn : NtfnStateRel N Z.T (L.mem s') σ' :=
    J.ntfn.frame hP.n (fun b hb hf => FD.wr.mem_eq hb fun h =>
      h.elim (nfoot_offMWrA N1 J.ipcPlace.notification hf) (nfoot_domA N1 J.ipcPlace.notification hf)) kv
  have reply : ReplyStackRelA (L.mem s') Rp Z.C σ' (scNameA m) stack := by
    refine J.reply.frame (fun r hr => ?_) (fun c _ x k h => ?_) (fun r hr x hx => ?_)
    · obtain ⟨r32, -, rfit⟩ := hP.e.rep r hr
      have one : ∀ o : U64, o.val < 32 → o.val % 8 = 0 → L.mem s' (wa r o) = L.mem s (wa r o) := by
        intro o o1 o2
        have v : (wa r o).val = r.val + o.val := by rw [wa_valm]; exact Nat.mod_eq_of_lt (by omega)
        refine FD.wr.mem_eq ?_ (fun h => h.elim
          (other_offMWrA N1 (J.ipcPlace.reply r hr) (by omega) (by omega))
          (th_domA N1 (J.ipcPlace.reply r hr) (by intro e; cases e) (by omega)
            (show (wa r o).val < r.val + 32 by omega)))
        show (wa r o).val % 8 = 0
        omega
      have n16 : (layout.reply.NEXT).val = 16 := by unfold layout.reply.NEXT; rfl
      have p8 : (layout.reply.PREV).val = 8 := by unfold layout.reply.PREV; rfl
      exact ⟨one _ (by omega) (by omega), one _ (by omega) (by omega)⟩
    · exact ⟨x, k, by rw [hk]; exact h, rfl⟩
    · obtain ⟨x0, h0⟩ := J.ep.reply r hr
      have h1 : σ'.kheap (specPtr r) = some (.reply x0) := by rw [hk]; exact h0.1
      rw [h1] at hx
      obtain rfl := KernelObject.reply.inj (Option.some.inj hx)
      exact ⟨x0, h0.1, rfl⟩
  have bufCover : BufCover st Z.T Bf s' σ' :=
    J.bufCover_wA FD.wr (fun t ht K hK h => h.elim (tcbK_offMWrA N1 ht (by omega) (by omega))
        (tcbK_domSA N1 ht (by omega)))
      (fun p x h => ⟨x, by rw [hk]; exact h, rfl, rfl⟩)
  have bq : BlkQueuedA Z.T E N (L.mem s') σ' :=
    J.blkQ.keepA (fun u hu => by
        rw [Notif.tBlockA_eq]; exact tw u hu 3336#u64 (by simp) (by simp) (by simp))
      (fun u _ x h => Or.inr ⟨x, by rw [← hk]; exact h, rfl⟩)
      (fun p y h => by rw [hk]; exact h) (fun p y h => by rw [hk]; exact h)
  have rv : RunVcpuInv st Z.T s' := J.runVcpu.rvSt fun y hy => by
    refine ⟨?_, ?_⟩
    · rw [stA_eq]; exact tw y hy 3328#u64 (by simp) (by simp) (by simp)
    · exact tw y hy 3672#u64 (by simp) (by simp) (by simp)
  have scCov : ScCovA Z.C m σ' := fun p x k h => J.scCov p x k (by rw [← hk]; exact h)
  have j := JStage3A.j57_stepDA J w σ'
  exact JStage3A.of_schedWrD (J5 := J5A st) (Rj := J7R2A st ar nA) J (Q := Q) (Rl := Z.R) (curOf := Z.curOf)
    (curScOf := Z.curScOf) (s' := s') (a' := a) (σ' := σ') w HS SSz (QKeepN.of_kheap hk) hum J.j.1.ar (fun _ _ => rfl)
    (fun t ht y hy => J.bufAl t ht y (by rw [← hk]; exact hy))
    ⟨JStage3A.ent_stepDA J w blk, sysl⟩ sq poolOff Y.sched scCov ep ntfn reply bufCover
    (J.idleNoFault.of_skeep FD.keep) Y.mcp Y.links sinv (J.sidle.congr hk hidle htime) rv bq symL schedValid j.1 j.2
    hdom

end

/-! ## The spec decodes of the accepted messages -/

private theorem domGetsA {α β : Type} (g : Fl4SpecA64.State Unit → α) (σ : State Unit)
    (f : α → SEMonad Unit β) :
    ((Fl4Spec.NonDetE.liftE <| Fl4Spec.NonDet.gets g) >>= f).run σ = (f (g σ)).run σ :=
  run_bind_okD (run_liftEA (show Fl4Spec.NonDet.gets g σ = ({(g σ, σ)}, False) from rfl)) f

/-- The accepted `DomainScheduleConfigure` message: index 0, domain 0, a duration of at most `maxDomainDuration`
that is non-zero when the schedule starts at index 0. -/
theorem domainConfigure_okA {σ : State Unit} (hlen : σ.domainList.length = 2) (rest : List U64) {dur : U64}
    (hmax : dur.val < 2 ^ 56) (hst : dur = 0#u64 → σ.domainStartIndex ≠ 0) :
    (decodeDomainScheduleConfigure (Z := Unit) (((0#u64 : U64) :: 0#u64 :: dur :: rest).map UScalar.bv)).run σ =
      ({(.ok (.invokeDomainScheduleConfigure 0 0 (ucast domainDurationLen dur.bv)), σ)}, False) := by
  unfold decodeDomainScheduleConfigure
  simp only [Fl4Spec.NonDetE.whenE]
  rw [if_neg (show ¬ (((0#u64 : U64) :: 0#u64 :: dur :: rest).map UScalar.bv).length < 2 + timeArgLen by
    simp [timeArgLen]), ndE_pure_bindD]
  have a0 : unat (Fl4SpecA64.the (((0#u64 : U64) :: 0#u64 :: dur :: rest).map UScalar.bv)[0]?) = 0 := rfl
  have a1 : Fl4SpecA64.the (((0#u64 : U64) :: 0#u64 :: dur :: rest).map UScalar.bv)[1]? = (0#u64 : U64).bv := rfl
  have a2 : parseTimeArg 2 (((0#u64 : U64) :: 0#u64 :: dur :: rest).map UScalar.bv) = dur.bv := rfl
  simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, a0, a1, a2]
  rw [domGetsA]
  have u0 : unat (0#u64 : U64).bv = 0 := rfl
  have ndom : ¬ (0 : Nat) ≥ numDomains := by
    have := numDomains_not_zero
    omega
  have ndur : ¬ dur.bv > maxDomainDuration := by
    intro h
    have h' := BitVec.lt_def.1 h
    have mxs : maxDomainDuration.toNat = 2 ^ 56 - 1 := by decide
    rw [mxs] at h'
    change 2 ^ 56 - 1 < dur.val at h'
    omega
  have nz : ¬ (dur.bv = 0 ∧ (0#u64 : U64).bv ≠ 0) := fun h => h.2 rfl
  rw [if_neg (show ¬ (0 : Nat) ≥ σ.domainList.length - 1 by omega), ndE_pure_bindD, u0, if_neg ndom,
    ndE_pure_bindD, if_neg ndur, ndE_pure_bindD, if_neg nz, ndE_pure_bindD, domGetsA]
  have ns : ¬ ((0 : Nat) = σ.domainStartIndex ∧ dur.bv = 0) := fun h =>
    hst (UScalar.eq_of_val_eq (show dur.val = 0 by
      have := congrArg BitVec.toNat h.2
      exact this)) h.1.symm
  rw [if_neg ns, ndE_pure_bindD]
  rfl

/-- The accepted `DomainScheduleSetStart` message: an index in the table whose entry is not the end marker. -/
theorem domainSetStart_okA {σ : State Unit} (hlen : σ.domainList.length = 2) (rest : List U64) {idx : U64}
    (hidx : idx.val < 2) (hne : Fl4SpecA64.the σ.domainList[idx.val]? ≠ domainEndMarker) :
    (decodeDomainScheduleSetStart (Z := Unit) ((idx :: rest).map UScalar.bv)).run σ =
      ({(.ok (.invokeDomainScheduleSetStart idx.val), σ)}, False) := by
  unfold decodeDomainScheduleSetStart
  simp only [Fl4Spec.NonDetE.whenE]
  rw [if_neg (show ¬ ((idx :: rest).map UScalar.bv).length = 0 by simp), ndE_pure_bindD]
  have a0 : unat (Fl4SpecA64.the ((idx :: rest).map UScalar.bv)[0]?) = idx.val := rfl
  simp only [Fl4Spec.NonDetE.returnOk, ndE_pure_bindD, a0]
  rw [domGetsA, if_neg (show ¬ idx.val ≥ σ.domainList.length by omega), ndE_pure_bindD, if_neg hne,
    ndE_pure_bindD]
  rfl

/-! ## The two arms at a syscall entry -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type} {ar : machine.Arch A}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {N E Rp : Set U64} {Bf : Set (U64 × Fl4SpecA64.Word)} {stack : U64 → List U64} {κ : U64 → U64}
  {n : Nat} {s : S} {a : A} {σ : State Unit} {m : McState}

private theorem domNumA : (layout.NUM_DOMAINS).val = 1 := by
  simp [layout.NUM_DOMAINS, fl4_abi.config.NUM_DOMAINS]

set_option maxHeartbeats 4000000 in
/-- **`DomainScheduleConfigure` at a syscall entry** (module docstring): the only accepted index and domain are 0. -/
theorem JSyscallA.domConfigureA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {slot len buf dur : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Domain)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hl : ¬ len < 3#u64) (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok 0#u64)
    (hd : msg.syscall_arg st s (L.curW s) buf 1#u64 = ok 0#u64)
    (hu : msg.syscall_arg st s (L.curW s) buf 2#u64 = ok dur) (hmax : dur.val < 2 ^ 56)
    (hend : dur = 0#u64 → domStartWordA (st := st) s ≠ 0#u64) :
    ∃ σ1 σ2 s2,
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeDomain (Z := Unit) (.invokeDomainScheduleConfigure 0 0 (ucast domainDurationLen dur.bv)) σ1 =
        ({((), σ2)}, False) ∧
      syscall.decode_invocation st ar s a fl4_abi.label.DomainScheduleConfigure len slot (capA st s slot) blk call don
        false buf extra = ok (.Ok (), s2, a) ∧
      Sched.BodyOKA σ2 m ∧ σ2.curThread = σ.curThread ∧
      ∃ Q, JStage3A st AR { Z with Q := Q } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  obtain ⟨xc, hxc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run J.toJStage3EntryA.curNotVmA RS.cur RS.vs
    RS.vc
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst J1
  have N1 := J1.sr.toSchedSRN
  have fit := N1.ksFit
  have al := N1.ksb_al
  have cpu : (L.cpu s1).val < 128 := by
    obtain ⟨k, -, hk, hcs⟩ := N1.csN
    exact lt_of_lt_of_le ((hcs _).1 N1.sch.cpuCs) hk
  have nd := J1.domOK
  -- the schedule words
  have a192 : layout.ks.DOM_SCHEDULE = ok 192#u64 := by
    unfold layout.ks.DOM_SCHEDULE layout.WORD
    rfl
  have o0 : wa 192#u64 (core.num.U64.wrapping_mul 0#u64 16#u64) = 192#u64 := by decide
  have o8 : wa (192#u64 : U64) 8#u64 = 200#u64 := by decide
  have eset : sched.set_dom_sched st s1 0#u64 0#u64 dur =
      ok (domWrA (st := st) (domWrA (st := st) s1 192#u64 0#u64) 200#u64 dur) := by
    unfold sched.set_dom_sched
    simp only [lift, bind_ok, a192, o0, o8, eq_of_spec_fd (obj.ks_set.spec (L := L) _ _ _)]
  -- the decode
  have hdec : syscall.decode_invocation st ar s a fl4_abi.label.DomainScheduleConfigure len slot (capA st s slot) blk
      call don false buf extra =
      ok (.Ok (), domWrA (st := st) (domWrA (st := st) s1 192#u64 0#u64) 200#u64 dur, a) := by
    rw [hcap, decodeDomain_programA, if_neg Bool.false_ne_true]
    unfold domain.decode
    have ne : fl4_abi.label.DomainScheduleConfigure ≠ fl4_abi.label.DomainSetSet := by
      intro h
      have := congrArg UScalar.val h
      rw [Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainScheduleConfigure.val_eq,
        Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainSetSet.val_eq] at this
      omega
    simp only [cur_thread_ok, bind_ok, if_neg ne, if_pos rfl, if_true, if_neg hl, hi, hd, hu]
    obtain ⟨i, ei, iv⟩ := spec_existsA (U64.sub_spec (x := layout.NUM_DOMAIN_SCHEDULES) (y := 1#u64)
      (by have := domTwoA; scalar_tac))
    have iv1 : i.val = 1 := by have := domTwoA; scalar_tac
    have c1 : ¬ (0#u64 : U64) ≥ i := by
      have z : (0#u64 : U64).val = 0 := rfl
      scalar_tac
    have c2 : ¬ (0#u64 : U64) ≥ layout.NUM_DOMAINS := by
      have z : (0#u64 : U64).val = 0 := rfl
      have := domNumA
      scalar_tac
    obtain ⟨mx, emx, mxv⟩ := spec_existsA
      (WP.spec_mono Fl4ProofsA64.P0.Consts.domain.MAX_DURATION.spec
        (fun v (h : _) => (show v.val = 2 ^ 56 - 1 by subst h; rfl)))
    have c3 : ¬ dur > mx := by
      intro h
      have : mx.val < dur.val := by scalar_tac
      omega
    have es : obj.ks_get st s layout.ks.DOM_SCHED_START = ok (domStartWordA (st := st) s) :=
      eq_of_spec_fd (obj.ks_get.spec (L := L) s _)
    simp only [ei, bind_ok, if_neg c1, if_neg c2, emx, if_neg c3, es]
    have hz : (0#u64 != 0#u64) = false := by simp
    by_cases h0 : dur = 0#u64
    · have ne0 : ¬ (0#u64 : U64) = domStartWordA (st := st) s := fun h => hend h0 h.symm
      simp only [if_pos h0, hz, Bool.false_eq_true, ↓reduceIte, if_neg ne0, hst, bind_ok, eset]
    · simp only [if_neg h0]
      split <;> simp only [if_neg h0, hst, bind_ok, eset]
  -- the spec state
  have Y1 : YieldQueueRelA (st := st) Z m κ s1 _ :=
    ⟨J1.sr, fun _ hu _ hx => (J1.ep.at_tcb hu hx).st, J1.mcp, J1.yieldRel⟩
  obtain ⟨Y2, F2⟩ := writeDomainGlobalA Y1 (o := 192#u64) (by decide) (by decide) 0#u64
    (fun h => absurd h (by decide)) (stUpdA σ σ.curThread xc .restart).domainIndex
  rw [if_neg (show (192#u64 : U64) ≠ 16#u64 by decide)] at Y2 F2
  obtain ⟨Y3, F3⟩ := writeDomainGlobalA Y2 (o := 200#u64) (by decide) (by decide) dur
    (fun h => absurd h (by decide)) (stUpdA σ σ.curThread xc .restart).domainIndex
  rw [if_neg (show (200#u64 : U64) ≠ 16#u64 by decide)] at Y3 F3
  have F23 := F2.trans F3 rfl rfl
  have Y4 := Y3.domSpecA ((stUpdA σ σ.curThread xc .restart).domainList.set 0 (0, ucast domainDurationLen dur.bv))
    (stUpdA σ σ.curThread xc .restart).domainStartIndex
  have nd2 := nd.configureA fit al cpu hmax
  -- the record
  have blk := (post_of_okA (domain.decode.dfK (st := st) (ar := ar) hA s a fl4_abi.label.DomainScheduleConfigure len
    buf extra (hcap ▸ J.decPreA hslot hext)) (by
      have h := hdec
      rw [hcap, decodeDomain_programA, if_neg Bool.false_ne_true] at h
      exact h)).2
  obtain ⟨-, -, sysl, symL, -, userOK, -⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := fl4_abi.label.DomainScheduleConfigure)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ m
  have J2 := J1.of_domStepA (Q := Z.Q)
    (σ' := { stUpdA σ σ.curThread xc .restart with
      domainList := (stUpdA σ σ.curThread xc .restart).domainList.set 0 (0, ucast domainDurationLen dur.bv) })
    ⟨F23.wr, SKeepA.of_kheap rfl, SSzA.of_kheap rfl⟩ rfl
    { kh := fun _ => Or.inl rfl, irqS := rfl, irqN := rfl, asid := rfl, vcur := rfl, cdt := rfl, orig := rfl }
    rfl rfl (BitVec.le_refl _) blk sysl symL userOK Y4 { J1.sinv with irqN := { J1.sinv.irqN with } } { J1.schedValid with } nd2
  have B : Sched.BodyOKA (stUpdA σ σ.curThread xc .restart) m :=
    Sched.BodyOKA.ofRqAct J hxc ⟨(stUpdA σ σ.curThread xc .restart).readyQueues, Or.inl rfl⟩
  refine ⟨_, { stUpdA σ σ.curThread xc .restart with
    domainList := (stUpdA σ σ.curThread xc .restart).domainList.set 0 (0, ucast domainDurationLen dur.bv) }, _, hsp,
    ?_, hdec, { B with }, rfl, Z.Q, J2⟩
  rfl

set_option maxHeartbeats 4000000 in
/-- **`DomainScheduleSetStart` at a syscall entry** (module docstring): the entry at `idx` has a non-zero duration. -/
theorem JSyscallA.domSetStartA (hA : P0.ArchTotal ar) (hM : MaxSpi ar) (hPl : ArchPlat ar)
    (J : JSyscallA st AR Z H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st) (J7A st (J7R2A st ar hPl.ipa)) s a σ m)
    (hfm : A64FrameMasks st s)
    {slot len buf idx w : U64} {blk call don : Bool} {extra : Aeneas.Std.Array obj.Slot 3#usize}
    (hslot : slot ∈ OS) (hcov : SlotCov st OS s slot) (hcap : capA st s slot = .Domain)
    (hext : ∀ x ∈ extra.val, x ≠ 0#u64 → x ∈ OS) (hSC : ∀ x ∈ extra.val, x ≠ 0#u64 → SlotCov st OS s x)
    (hl : ¬ len < 1#u64) (hi : msg.syscall_arg st s (L.curW s) buf 0#u64 = ok idx)
    (hidx : idx < layout.NUM_DOMAIN_SCHEDULES) (hw : sched.dom_sched_duration st s idx = ok w) (hw0 : w ≠ 0#u64) :
    ∃ σ1 σ2 s2,
      setThreadState (Z := Unit) σ.curThread .restart σ = ({((), σ1)}, False) ∧
      invokeDomain (Z := Unit) (.invokeDomainScheduleSetStart idx.val) σ1 = ({((), σ2)}, False) ∧
      syscall.decode_invocation st ar s a fl4_abi.label.DomainScheduleSetStart len slot (capA st s slot) blk call don
        false buf extra = ok (.Ok (), s2, a) ∧
      Sched.BodyOKA σ2 m ∧ σ2.curThread = σ.curThread ∧
      ∃ Q, JStage3A st AR { Z with Q := Q } H OS U Ac Pp Tb Lv ia ie N E Rp Bf stack κ n (J5A st)
        (J7A st (J7R2A st ar hPl.ipa)) s2 a σ2 m := by
  have RS : RsSiteA (L := L) Z H OS Ac Pp Tb Lv s := J.toJStage3A.rsSiteA hext hslot hcov J.actW J.running J.cur
  obtain ⟨xc, hxc, hst, hsp, J1, -, -, -⟩ := J.toJStage3A.of_restartCurA
    RS.pl.choose_spec.choose_spec.choose_spec.choose_spec RS.sym RS.run J.toJStage3EntryA.curNotVmA RS.cur RS.vs
    RS.vc
  generalize L.wr s (stA (L.curW s)) sched.TS_RESTART = s1 at hst J1
  have N1 := J1.sr.toSchedSRN
  have fit := N1.ksFit
  have al := N1.ksb_al
  have cpu : (L.cpu s1).val < 128 := by
    obtain ⟨k, -, hk, hcs⟩ := N1.csN
    exact lt_of_lt_of_le ((hcs _).1 N1.sch.cpuCs) hk
  have nd := J1.domOK
  have Y1 : YieldQueueRelA (st := st) Z m κ s1 (stUpdA σ σ.curThread xc .restart) :=
    ⟨J1.sr, fun _ hu _ hx => (J1.ep.at_tcb hu hx).st, J1.mcp, J1.yieldRel⟩
  obtain ⟨Y2, F2⟩ := writeDomainGlobalA Y1 (o := 32#u64) (by decide) (by decide) idx
    (fun h => absurd h (by decide)) (stUpdA σ σ.curThread xc .restart).domainIndex
  rw [if_neg (show (32#u64 : U64) ≠ 16#u64 by decide)] at Y2 F2
  obtain ⟨Y3, F3⟩ := writeDomainGlobalA Y2 (o := 16#u64) (by decide) (by decide) 0#u64
    (fun h => absurd h (by decide)) (stUpdA σ σ.curThread xc .restart).domainIndex
  rw [if_pos rfl] at Y3 F3
  obtain ⟨Y4, F4⟩ := writeDomainGlobalA Y3 (o := 24#u64) (by decide) (by decide) 0#u64
    (fun h => absurd h (by decide)) 0
  rw [if_neg (show (24#u64 : U64) ≠ 16#u64 by decide)] at Y4 F4
  have F24 := (F2.trans F3 rfl rfl).trans F4 rfl rfl
  have Y5 := Y4.domSpecA (stUpdA σ σ.curThread xc .restart).domainList idx.val
  have nd2 := nd.setStartA fit al cpu hidx
  -- `reschedule_required`
  have Yw : YieldQueueRelA (st := st) Z m κ
      (domWrA (st := st) (domWrA (st := st) (domWrA (st := st) s1 32#u64 idx) 16#u64 0#u64) 24#u64 0#u64)
      { stUpdA σ σ.curThread xc .restart with domainStartIndex := idx.val, domainTime := 0, domainIndex := 0 } := Y5
  have Fw : MFrDA (st := st) Z m s1
      (domWrA (st := st) (domWrA (st := st) (domWrA (st := st) s1 32#u64 idx) 16#u64 0#u64) 24#u64 0#u64)
      (stUpdA σ σ.curThread xc .restart)
      { stUpdA σ σ.curThread xc .restart with domainStartIndex := idx.val, domainTime := 0, domainIndex := 0 } :=
    ⟨F24.wr, SKeepA.of_kheap rfl, SSzA.of_kheap rfl⟩
  obtain ⟨s5, e5, σ5, Q5, hres, hk5, -, Y6, F6⟩ := spec_existsA (yieldRescheduleA Yw)
  have hact : (stUpdA σ σ.curThread xc .restart).schedulerAction = .resumeCurThread := J.act
  have e5σ : σ5 = { stUpdA σ σ.curThread xc .restart with
      domainStartIndex := idx.val, domainTime := 0, domainIndex := 0, schedulerAction := .chooseNewThread } := by
    have h := rescheduleRequired_noswitchA (σ := { stUpdA σ σ.curThread xc .restart with
        domainStartIndex := idx.val, domainTime := 0, domainIndex := 0 }) (fun t h => by
      change (stUpdA σ σ.curThread xc .restart).schedulerAction = .switchThread t at h
      rw [hact] at h; cases h)
    exact (Prod.mk.inj (Set.singleton_eq_singleton_iff.1 (congrArg Prod.fst (hres.symm.trans h)))).2
  subst e5σ
  have nd5 : NdOKA (st := st) s5 { stUpdA σ σ.curThread xc .restart with
      domainStartIndex := idx.val, domainTime := 0, domainIndex := 0, schedulerAction := .chooseNewThread } := by
    refine nd2.keepS Yw.sched.toSchedSRN (DomKeepA.ofKey rfl) F6.wr.1 F6.wr.2.1 (fun b hb hd => F6.wr.mem_eq hb ?_)
    intro h
    have kb : L.ksb (domWrA (st := st) (domWrA (st := st) (domWrA (st := st) s1 32#u64 idx) 16#u64 0#u64) 24#u64
        0#u64) = L.ksb s1 := by simp only [domWrA_ksb]
    rw [kb] at hd
    exact J1.dom_offStepA hd (schedStepW_mwr (mwr_back rfl rfl (SSzA.of_kheap rfl) kb h))
  -- the decode
  have a32 : layout.ks.DOM_SCHED_START = 32#u64 := by unfold layout.ks.DOM_SCHED_START; rfl
  have a16 : layout.ks.DOMAIN_TIME = 16#u64 := by unfold layout.ks.DOMAIN_TIME; rfl
  have a24 : layout.ks.DOM_SCHED_IDX = 24#u64 := by unfold layout.ks.DOM_SCHED_IDX; rfl
  have hdec : syscall.decode_invocation st ar s a fl4_abi.label.DomainScheduleSetStart len slot (capA st s slot) blk
      call don false buf extra = ok (.Ok (), s5, a) := by
    rw [hcap, decodeDomain_programA, if_neg Bool.false_ne_true]
    unfold domain.decode
    have ne1 : fl4_abi.label.DomainScheduleSetStart ≠ fl4_abi.label.DomainSetSet := by
      intro h
      have := congrArg UScalar.val h
      rw [Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainScheduleSetStart.val_eq,
        Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainSetSet.val_eq] at this
      omega
    have ne2 : fl4_abi.label.DomainScheduleSetStart ≠ fl4_abi.label.DomainScheduleConfigure := by
      intro h
      have := congrArg UScalar.val h
      rw [Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainScheduleSetStart.val_eq,
        Fl4ProofsA64.P0.Consts.fl4_abi.label.DomainScheduleConfigure.val_eq] at this
      omega
    have c1 : ¬ idx ≥ layout.NUM_DOMAIN_SCHEDULES := by scalar_tac
    obtain ⟨i1, ei, iv⟩ := spec_existsA (U64.sub_spec (x := layout.NUM_DOMAIN_SCHEDULES) (y := 2#u64)
      (by have := domTwoA; scalar_tac))
    have iv1 : i1 = 0#u64 := by
      apply UScalar.eq_of_val_eq
      have := domTwoA
      show i1.val = 0
      scalar_tac
    simp only [cur_thread_ok, bind_ok, if_neg ne1, if_neg ne2, if_pos rfl, if_true, if_neg hl, hi, if_neg c1, hw,
      if_neg hw0, hst, a32, a16, a24, eq_of_spec_fd (obj.ks_set.spec (L := L) _ _ _), ei, iv1, e5]
  have blk := (post_of_okA (domain.decode.dfK (st := st) (ar := ar) hA s a fl4_abi.label.DomainScheduleSetStart len
    buf extra (hcap ▸ J.decPreA hslot hext)) (by
      have h := hdec
      rw [hcap, decodeDomain_programA, if_neg Bool.false_ne_true] at h
      exact h)).2
  obtain ⟨-, -, sysl, symL, -, userOK, -⟩ := J.decodeFinA hA hM hPl hfm hslot hcov
    (rfl : capA st s slot = capA st s slot) hext hSC (lbl := fl4_abi.label.DomainScheduleSetStart)
    (by rw [hcap]; simp [DecArmS1aEnt, DecArmQH, DecArmQZ2, DecArmKQ2, DecArmKQ, capFam])
    (fun _ h => by rw [hcap] at h; cases h) (fun _ h => by rw [hcap] at h; cases h) hdec σ m
  have F := Fw.transA F6 rfl rfl
  have SI : SInvXA { stUpdA σ σ.curThread xc .restart with
      readyQueues := (stUpdA σ σ.curThread xc .restart).readyQueues, schedulerAction := .chooseNewThread } m n :=
    J1.sinv.chooseRqA _ fun _ _ _ h => Or.inl h
  have V : SchedValidA { stUpdA σ σ.curThread xc .restart with
      readyQueues := (stUpdA σ σ.curThread xc .restart).readyQueues, schedulerAction := .chooseNewThread } :=
    J1.schedValid.chooseRqA _ fun _ _ _ h => Or.inl h
  have J2 := J1.of_domStepA (Q := Q5)
    (σ' := { stUpdA σ σ.curThread xc .restart with
      domainStartIndex := idx.val, domainTime := 0, domainIndex := 0, schedulerAction := .chooseNewThread })
    F rfl { kh := fun _ => Or.inl rfl, irqS := rfl, irqN := rfl, asid := rfl, vcur := rfl, cdt := rfl, orig := rfl }
    rfl rfl (BitVec.le_refl _) blk sysl symL userOK Y6 { SI with irqN := { SI.irqN with } } { V with } nd5
  have B : Sched.BodyOKA { stUpdA σ σ.curThread xc .restart with schedulerAction := .chooseNewThread } m :=
    Sched.BodyOKA.ofRqAct J hxc ⟨(stUpdA σ σ.curThread xc .restart).readyQueues, Or.inr rfl⟩
  have espec : domainSetStart (Z := Unit) idx.val (stUpdA σ σ.curThread xc .restart) =
      ({((), { stUpdA σ σ.curThread xc .restart with
        domainStartIndex := idx.val, domainTime := 0, domainIndex := 0, schedulerAction := .chooseNewThread })},
        False) := by
    have len2 : (stUpdA σ σ.curThread xc .restart).domainList.length = 2 := nd.len.trans domTwoA
    unfold domainSetStart
    rw [nd_bind_oneSc (a := ()) (s' := { stUpdA σ σ.curThread xc .restart with domainStartIndex := idx.val }) (by rfl),
      nd_bind_oneSc (a := ()) (s' := { stUpdA σ σ.curThread xc .restart with
        domainStartIndex := idx.val, domainTime := 0 }) (by rfl),
      nd_gets_bindSc]
    change (Fl4Spec.NonDet.modify (fun s : State Unit => { s with
      domainIndex := (stUpdA σ σ.curThread xc .restart).domainList.length - 2 }) >>= fun _ =>
        rescheduleRequired (Z := Unit)) _ = _
    rw [len2, nd_bind_oneSc (a := ()) (s' := { stUpdA σ σ.curThread xc .restart with
        domainStartIndex := idx.val, domainTime := 0, domainIndex := 0 }) (by rfl)]
    exact hres
  exact ⟨_, _, _, hsp, espec, hdec, { B with }, rfl, Q5, J2⟩

end

end

end Fl4ProofsA64.P3
