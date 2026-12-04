/-
P3 (aarch64, A64-P3 S3 gen 17, ruling 17:58Z item 1): **the CNode decode from the front end** — `cnode_decode_refinesA`
(`P3/CnodeRotA`) with its label, argument and extra-cap case hypotheses discharged from `P3/FrontEndExtraA`'s `J`
facts (x86: the front-fact half of `P3JCnCp.decCnCpSt`, `cnode_canon` of `P3/FrontEndLabel`).

* **The label** (x86 `cnode_canon`): FL4's dispatcher hands l4v's decoders `fl4SpecLabel w` (`Ext/Label`: l4v's number
  of FL4's label `w`, 0 for an FL4-only one). `invocationType_fromEnumA` (l4v's `invocation_type` of l4v's number of
  a label is that label), `gen_specWordA` (`gen_invocation_type ∘ specLabelWord = fl4GenA`), `fl4Gen_tableA` (FL4's 74
  labels: 21..28 are l4v's eight CNode labels, every other number no CNode label), `cnodeDec_outA`, and
  **`cnode_canonA`**: a spec word `sl` with `gen_invocation_type sl = cnodeLabelOfA lbl` on which the CNode decoder
  runs as on `fl4SpecLabel lbl`.
* **`cnode_decode_frontA`**: `cnode.decode` at the message label `info.label`, length `msgLenA info buf` and the
  looked-up extra slots refines `decodeCnodeInvocation (fl4SpecLabel mi.miLabel) (getMrs words) ac (extra caps)`
  for Copy / Mint / Move / Mutate / Rotate (24..28) and every label outside 21..28: the label from
  `JAtZA.frontJ` (`info.label.bv = mi.miLabel`) and `cnode_canonA`, `hlen` / `hargs` from `JAtZA.argsJ`, the extra
  caps' `ExtraRel2A` from `JAtZA.frontJ`'s `ExtraOKA` by `ExtraOKA.rel2`.

Case hypotheses (decode-site, not named premises): `cnode_decode_refinesA`'s own (`JEntA.restartA`'s `P`, `Y`, `hrun`,
`hcur`, `hvs`, `hvc`; the tree `hT`, `hsub`, `hnul`; the cap `hca`, `hcv`), and FrontEndExtraA's **`RegViewA`** /
**`BufViewA`** [J-side decode-site hypotheses, discharged when S4's IPC relation enters `JAtZA`]. (Gen 18, ruling
18:13Z item 2: gen 17's `hnz`, slots of `th` nonzero, is now `PlaceA.nz` / `PlaceA.slot_ne0` and no longer a
hypothesis; statement changed.) No named premise. New module.
-/
import Fl4ProofsA64.P3.FrontEndExtraA
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Classical

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

/-! ## The label -/

section lbl
open Fl4SpecA64

set_option maxRecDepth 8000 in
theorem enum_fromEnumA (l : InvocationLabel) : InvocationLabel.enum[l.fromEnum]? = some l ∧ l.fromEnum < 62 := by
  cases l with
  | genInvocationLabel g => cases g <;> decide
  | archInvocationLabel g => cases g <;> decide

/-- l4v's `invocation_type` of l4v's number of a label is that label. -/
theorem invocationType_fromEnumA (l : InvocationLabel) :
    invocationType (BitVec.ofNat 64 l.fromEnum) = l := by
  obtain ⟨he, hlt⟩ := enum_fromEnumA l
  have hd : dataToNat (BitVec.ofNat 64 l.fromEnum) = l.fromEnum := by
    show (BitVec.ofNat 64 l.fromEnum).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold invocationType
  rw [if_pos ⟨l, hd.symm⟩, hd]
  unfold InvocationLabel.toEnum
  rw [he]; rfl

/-- The generic label l4v's decoders see for an FL4 label. -/
def fl4GenA : Fl4Label → GenInvocationLabels
  | .spec (.genInvocationLabel g) => g
  | _ => .invalidInvocation

theorem gen_specWordA (x : Fl4Label) : genInvocationType (specLabelWord x) = fl4GenA x := by
  cases x with
  | spec l =>
    unfold specLabelWord genInvocationType
    rw [invocationType_fromEnumA]
    cases l <;> rfl
  | ext e =>
    have h0 : specLabelWord (.ext e) =
        BitVec.ofNat 64 (InvocationLabel.genInvocationLabel .invalidInvocation).fromEnum := by
      show (0 : Data) = _; decide
    rw [h0]; unfold genInvocationType; rw [invocationType_fromEnumA]; rfl

/-- `cnodeLabelOfA` on the label's number. -/
def cnodeLabN (n : Nat) : GenInvocationLabels :=
  if n = 21 then .cnodeRevoke else if n = 22 then .cnodeDelete
  else if n = 23 then .cnodeCancelBadgedSends else if n = 24 then .cnodeCopy
  else if n = 25 then .cnodeMint else if n = 26 then .cnodeMove
  else if n = 27 then .cnodeMutate else if n = 28 then .cnodeRotate
  else .invalidInvocation

theorem cnodeLabelOfA_eqN (lbl : U64) : cnodeLabelOfA lbl = cnodeLabN lbl.val := rfl

/-- The generic label of FL4's label number `n`. -/
def fl4GenN (n : Nat) : GenInvocationLabels :=
  fl4GenA ((fl4Numbering[n]?).getD (.spec (.genInvocationLabel .invalidInvocation)))

set_option maxRecDepth 8000 in
/-- FL4's labels 21..28 are l4v's CNode labels, no other number is one. -/
theorem fl4Gen_tableA : ∀ n, n < 74 →
    (21 ≤ n ∧ n ≤ 28 → fl4GenN n = cnodeLabN n) ∧
    (¬ (21 ≤ n ∧ n ≤ 28) → fl4GenN n ∉ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate) := by
  decide

theorem fl4GenN_ge {n : Nat} (h : 74 ≤ n) : fl4GenN n = .invalidInvocation := by
  unfold fl4GenN
  rw [List.getElem?_eq_none (by show n ≥ 74; exact h)]; rfl

theorem fl4SpecLabel_genA (lbl : U64) : genInvocationType (fl4SpecLabel lbl.bv) = fl4GenN lbl.val := by
  unfold fl4SpecLabel fl4LabelOf; rw [gen_specWordA]; rfl

theorem cnodeDec_outA {l : Data} (h : genInvocationType l ∉ GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate)
    (args : List Data) (cap : Cap) (exs : List Cap) :
    decodeCnodeInvocation (Z := Unit) l args cap exs = Fl4Spec.NonDetE.throwError .illegalOperation := by
  rw [cnodeDecode_eqA]
  simp only [Fl4Spec.NonDetE.unlessE, if_neg h, Fl4Spec.NonDetE.throwError, ndE_throw_bindA]

/-- **The CNode label, canonically** (x86 `cnode_canon`): a spec word whose generic label is `cnodeLabelOfA lbl`, on
which the CNode decoder runs as on `fl4SpecLabel lbl`. -/
theorem cnode_canonA (lbl : U64) : ∃ sl : Data, genInvocationType sl = cnodeLabelOfA lbl ∧
    ∀ args cap exs, decodeCnodeInvocation (Z := Unit) (fl4SpecLabel lbl.bv) args cap exs =
      decodeCnodeInvocation sl args cap exs := by
  rw [cnodeLabelOfA_eqN]
  by_cases h : 21 ≤ lbl.val ∧ lbl.val ≤ 28
  · refine ⟨fl4SpecLabel lbl.bv, ?_, fun _ _ _ => rfl⟩
    rw [fl4SpecLabel_genA]; exact (fl4Gen_tableA lbl.val (by omega)).1 h
  · have hz : cnodeLabN lbl.val = .invalidInvocation := by
      unfold cnodeLabN; split_ifs <;> first | rfl | omega
    have hout : genInvocationType (fl4SpecLabel lbl.bv) ∉
        GenInvocationLabels.uptoEnum .cnodeRevoke .cnodeRotate := by
      rw [fl4SpecLabel_genA]
      by_cases h74 : lbl.val < 74
      · exact (fl4Gen_tableA lbl.val h74).2 h
      · rw [fl4GenN_ge (by omega)]; decide
    have h0 : genInvocationType (0 : Data) = .invalidInvocation := by
      have := gen_specWordA (.ext .tcbReadFpu); exact this
    refine ⟨0, by rw [h0, hz], fun args cap exs => ?_⟩
    rw [cnodeDec_outA hout, cnodeDec_outA (by rw [h0]; decide)]

end lbl

/-! ## The CNode decode at `J` -/

section
variable {S : Type} {st : machine.Store S} [L : LawfulStore st] {A : Type}
variable {AR : A → HwRootA → Prop} {Z : XSetsA} {H : Heap} {OS U Ac Pp Tb : Set U64} {Lv : U64 → Nat}
  {ia ie : Nat} {s : S} {a : A} {σ : Fl4SpecA64.State Unit} {m : Fl4SpecA64.McState}

set_option maxHeartbeats 4000000 in
/-- **`cnode::decode` from the front end** (module docstring; ruling 17:58Z item 1): at the message label, FL4's
message length and the looked-up extra slots, FL4's CNode decode refines l4v's on the label word FL4's dispatcher
hands it (`fl4SpecLabel mi.miLabel`), the `getMrs` words and the extra caps, for labels 24..28 and every label outside
21..28; the label, argument and extra-cap facts come from `JAtZA.frontJ` / `JAtZA.argsJ` / `ExtraOKA.rel2`. -/
theorem cnode_decode_frontA (arI : machine.Arch A) (E : JEntA (L := L) AR Z H OS U Ac Pp Tb Lv ia ie s a σ m)
    {Rp Nt : Set U64} {extra : Aeneas.Std.Array obj.Slot 3#usize} {slot : U64}
    (P : SysPlace st H Z.Cs H.frame Rp Nt OS s extra slot) (Y : SymL st H Z.Cs s)
    (hrun : Runnable (L.mem s (stA (L.curW s))))
    (hcur : (L.mem s (inqA (L.curW s)) &&& sched.Q_RELEASE) = 0#u64 ∧ L.mem s (scA (L.curW s)) ≠ 0#u64 ∧
      L.mem s (scA (L.curW s)) ∈ Ac)
    (hvs : ∀ b, VsR (L.ksb s) (utVsPtA st Pp Tb Lv s) b → Aligned b ∧ b ≠ stA (L.curW s))
    (hvc : ∀ v ∈ Z.V, stA (L.curW s) ≠ v ∧ stA (L.curW s) ≠ wa v 24#u64)
    (hT : TreeA st OS Z.G.chains Z.G.par s) (hsub : ∀ y, IsSlotA Z.th y → y ∈ OS)
    (hnul : ∀ y ∈ OS, ¬ IsSlotA Z.th y → capA st s y = .Null)
    (hRV : RegViewA (L.mem s) σ (L.curW s))
    {info : msginfo.MessageInfo} (hinfo : msg.msg_info st s (L.curW s) = ok info)
    {mi : Fl4SpecA64.MessageInfo}
    (hmi : Fl4SpecA64.getMessageInfo (Z := Unit) (specPtr (L.curW s)) σ = ({(mi, σ)}, False))
    {buf : U64} {buffer : Option Fl4SpecA64.ObjRef}
    (hBV : BufViewA (L.mem s) σ.machineState.underlyingMemory buf buffer)
    (hr2 : ipc.lookup_extra_caps st s (L.curW s) buf info = ok (.Ok extra))
    {exs : List (Fl4SpecA64.Cap × Fl4SpecA64.CslotPtr)}
    (her : (Fl4SpecA64.lookupExtraCaps (Z := Unit) (specPtr (L.curW s)) buffer mi).run σ = ({(.ok exs, σ)}, False))
    {argsU : List U64}
    (hmrs : Fl4SpecA64.getMrs (Z := Unit) (specPtr (L.curW s)) buffer mi σ = ({(argsU.map UScalar.bv, σ)}, False))
    (hl : info.label.val < 21 ∨ 28 < info.label.val ∨ (24 ≤ info.label.val ∧ info.label.val ≤ 28))
    (cap : capability.Cap) (ac : Fl4SpecA64.Cap) (hca : CapRelA cap ac) (hcv : CapValidA Z.th cap) :
    cnode.decode st arI s a info.label (msgLenA info buf) cap buf extra ⦃ res =>
      InvPostA (L := L) AR Z OS σ m (Fl4SpecA64.decodeCnodeInvocation (Fl4SpecA64.fl4SpecLabel mi.miLabel)
        (argsU.map UScalar.bv) ac (exs.map Prod.fst)) s a (res.1, res.2.1) ∧ res.2.2 = a ⦄ := by
  obtain ⟨hLb, hXO⟩ := E.j.1.frontJ hRV hinfo hmi hBV hr2 her
  obtain ⟨hLen, hArgs, -⟩ := E.j.1.argsJ hRV hinfo hmi hBV hmrs
  have hex := ExtraOKA.rel2 E.j.1.place (hXO extra exs rfl rfl)
  obtain ⟨sl, hsl, hdec⟩ := cnode_canonA info.label
  rw [← hLb, hdec]
  have hl' : info.label.val < 21 ∨ 28 < info.label.val ∨ (24 ≤ info.label.val ∧ info.label.val ≤ 27) ∨
      info.label.val = 28 := by omega
  exact cnode_decode_refinesA arI E P Y hrun hcur hvs hvc hT hsub hnul info.label sl hsl hl' (msgLenA info buf) buf
    argsU hLen hArgs cap ac hca hcv (exAtA extra 0) (exAtA extra 1) (exAtA_idx0 extra) (exAtA_idx1 extra) _ hex

end

end

end Fl4ProofsA64.P3
