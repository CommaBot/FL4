/-
P3 (aarch64, A64-P3 S3 gen 2, S4 step 1): **A64-Boot's `w0` plugged into the boot witness `jbootA`**.

A64-Boot's `w0` (`P1/BootWit`, merged from `par/a64-boot` `951b366d8`) is the kernel state after the steps of boot
that build the idle threads: the store `bst` / `bL` and the state `bootS kb ib nc r now mt` (memory `bootM`, core 0),
under the layout `BootLay kb ib nc`. This module proves

* **`bootLayA_of`**: `BootLay kb ib nc` and the idle area's distance from the FL4 pointer of l4v's `idle_sc_ptr` (`hsc`; gen 12:
  `fl4Ptr idle_sc_ptr = 0xffff_8000_0000_3000`, was `idle_sc_ptr` itself) give
  `BootLayA ib nc` (`BootLay` has no `scOff`: it is about FL4's own constants, `hsc` about l4v's);
* **`bootWordsA_w0`**: `BootWordsA bst (bootS kb ib nc r now mt) ib now nc`, every field read from `bootM` (the
  node words `nodeW`, the idle TCB words `tcbW`, the idle SC words `scW`: `nodeM`, `tcbM`, `tcbV`, `scM`);
* **`jbootA_w0`**: `JAtZAX ∧ SInvXA` at `w0` against `bootSA kb ib nc now mt`, for any `kb`, `ib`, `nc`, `r`, `now`, `mt`
  with `BootLay` and `hsc`;
* **`jbootA_w0_ex`**: the same at A64-Boot's concrete `boot_witness` layout (`kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`, 128 cores),
  where `hsc` is closed; the only premise left is the arch relation at boot;
* the P3 boot ghosts are P1's at `w0`: **`bootTA_eq`** (the TCBs are `bootH`'s), **`bootCA_eq`** (gen 3: the SCs
  are `bootH`'s, `JEntA.scs`) and **`bootOS_eq`** (gen 6: the slots of `bootThA` are A64 P1's `bootOS kb ib nc`,
  which since A64-Boot gen 6 holds the IRQ-node slots too).
* gen 3: `BootWordsA`'s IRQ fields at `w0` (the cleared block: `ksW_zero`) and the block's layout `bootKsA_of`, with
  the block's distance from l4v's `idle_sc_ptr` (`hsk`, closed at the concrete layout like `hsc`).

Named premises: `hAR : AR a bootHwA` **[P]** (the arch relation at boot; as `jbootA`). `jbootA`'s [J] premises
`BootWordsA` / `BootLayA` are discharged at `w0`; `hsc` is a hypothesis of the generic form and closed at the
concrete layout. No new [J] / [W].

`w1` (post-`create_root_task`, `P1/BootW1`) is not plugged in: its root CNode, untypeds and VSpace objects are not in
`bootSA` (S4's CNode / untyped / VSpace rows).
-/
import Fl4ProofsA64.P3.JBootA
import Fl4ProofsA64.P3.BootAddrA
import Fl4ProofsA64.P1.BootWit
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open fl4_core_a64 Fl4ProofsA64.P1 Fl4ProofsA64.P1.W7.R.ST Fl4ProofsA64.P1.W7.R.ST.BootWit

noncomputable section

local notation "wa" => core.num.U64.wrapping_add

section
variable {kb ib r now mt : U64} {nc : Nat}

/-- **`BootLay` gives `BootLayA`** (module docstring), with the idle area off l4v's `idle_sc_ptr`. -/
theorem bootLayA_of (P : BootLay kb ib nc) (hsc : 18446603336221208576 < ib.val ∨ ib.val + nc * 8192 ≤ 18446603336221208576) :
    BootLayA ib nc :=
  ⟨P.ib4k, P.ib0, P.nc0, P.nc128, P.ibw, hsc⟩

theorem idleTA_bwv (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) : bwv (ib.val + c * 8192) = idleTA ib c := by
  have hf := hL.fit
  apply UScalar.eq_of_val_eq
  rw [bwv_val (by omega), idleTA_val hL hc]; omega

theorem idleSA_bwv (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) :
    bwv (ib.val + c * 8192 + 4096) = idleSA ib c := by
  have hf := hL.fit
  apply UScalar.eq_of_val_eq
  rw [bwv_val (by omega), idleSA_val hL hc]; omega

theorem idleTA_val' (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) : (idleTA ib c).val = ib.val + c * 8192 := by
  rw [idleTA_val hL hc]; omega

theorem idleSA_val' (hL : BootLayA ib nc) {c : Nat} (hc : c < nc) :
    (idleSA ib c).val = ib.val + c * 8192 + 4096 := by
  rw [idleSA_val hL hc]; omega

/-- A slot address by value. -/
theorem slotAddrA_val {p : U64} {i : Nat} (h : p.val + i * 32 < 2 ^ 64) :
    (slotAddrA (specPtr p) (BitVec.ofNat 64 i)).val = p.val + i * 32 := by
  rw [slotAddrA_sp]
  show (p.bv + BitVec.ofNat 64 i * 32#64).toNat = _
  have e : p.bv.toNat = p.val := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, e]
  have hi : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [hi]
  omega

theorem w0_nodeT {c o : Nat} (ho : o = 0 ∨ o = 8) : nodeW ib c now o = bwv (ib.val + c * 8192) := by
  unfold nodeW; rw [if_pos (by omega)]

theorem w0_nodeS {c o : Nat} (ho : o = 24 ∨ o = 32) : nodeW ib c now o = bwv (ib.val + c * 8192 + 4096) := by
  unfold nodeW; rw [if_neg (by omega), if_pos (by omega)]

theorem w0_csc : layout.node.CUR_SC.val = 24 := by simp [layout.node.CUR_SC]
theorem w0_isc : layout.node.IDLE_SC.val = 32 := by simp [layout.node.IDLE_SC]
theorem w0_ctm : layout.node.CUR_TIME.val = 48 := by simp [layout.node.CUR_TIME]

/-- (gen 3) A word of the block below the nodes that `ksW` does not set is zero (the IRQ state words and the IRQ
node). -/
theorem ksW_zero {o : Nat} (h1 : o < 223488) (h2 : 224 ≤ o) : ksW ib nc r now o = 0#u64 := by
  unfold ksW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- (gen 3) **The block's layout at `w0`**, with its distance from l4v's `idle_sc_ptr` (`hsk`). -/
theorem bootKsA_of (P : BootLay kb ib nc) (hsk : 18446603336221208576 < kb.val ∨ kb.val + 788736 ≤ 18446603336221208576) :
    BootKsA kb ib nc :=
  ⟨P.kbw, P.apart, by have := P.kb64; omega, hsk⟩

/-- **The ASID table at `w0` is zero** (VS gen 1, `P3/VsBootA`; gen 12: here, for `BootWordsA.asid`). -/
theorem boot_asidW (P : BootLay kb ib nc) {hi : U64} (hh : hi.val < 128) :
    bootM kb ib nc r now mt (atAF kb hi) = 0#u64 := by
  have hv := atAF_valA (kb := kb) P.kbw hh
  have h128 := P.nc128
  rw [bootM_ks P.kbw (o := 772352 + 8 * hi.val) (by omega) (by omega)]
  unfold ksW
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **The boot words at `w0`** (module docstring). -/
theorem bootWordsA_w0 (P : BootLay kb ib nc) (hsc : 18446603336221208576 < ib.val ∨ ib.val + nc * 8192 ≤ 18446603336221208576)
    (hsk : 18446603336221208576 < kb.val ∨ kb.val + 788736 ≤ 18446603336221208576) :
    BootWordsA bst (bootS kb ib nc r now mt) kb ib now nc := by
  have hL := bootLayA_of P hsc
  have hw := P.ibw
  have hn : (0#u64 : U64).val < nc := P.nc0
  refine
    { cpu := rfl
      ksb := rfl
      ks := bootKsA_of P hsk
      idleT := fun c hc => (bootS_mem P _).trans <| (nodeM (r := r) (now := now) (mt := mt) P hc (by simp [layout.node.IDLE_THREAD])).trans (by
        rw [idle8, w0_nodeT (Or.inr rfl)]; exact idleTA_bwv hL hc)
      idleS := fun c hc => (bootS_mem P _).trans <| (nodeM (r := r) (now := now) (mt := mt) P hc (by simp [layout.node.IDLE_SC])).trans (by
        rw [w0_isc, w0_nodeS (Or.inr rfl)]; exact idleSA_bwv hL hc)
      curT := fun c hc => (bootS_mem P _).trans <| (nodeM (r := r) (now := now) (mt := mt) P hc (by simp [layout.node.CUR_THREAD])).trans (by
        rw [curth0, w0_nodeT (Or.inl rfl)]; exact idleTA_bwv hL hc)
      curS := fun c hc => (bootS_mem P _).trans <| (nodeM (r := r) (now := now) (mt := mt) P hc (by simp [layout.node.CUR_SC])).trans (by
        rw [w0_csc, w0_nodeS (Or.inl rfl)]; exact idleSA_bwv hL hc)
      act := (bootS_mem P _).trans <| (nodeM (r := r) (now := now) (mt := mt) P hn (by simp [layout.node.SCHED_ACTION])).trans (by
        rw [act_val]; exact nodeW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      time := (bootS_mem P _).trans <| (nodeM (r := r) (now := now) (mt := mt) P hn (by simp [layout.node.CUR_TIME])).trans
        (by rw [w0_ctm]; simp [nodeW])
      tst := fun c hc =>
        (bootS_mem P _).trans <| (tcbM (r := r) (now := now) (mt := mt) P hc (idleTA_val' hL hc) (K := layout.tcb.STATE) (by simp [layout.tcb.STATE])).trans
          (by simp [tcbW, layout.tcb.STATE])
      aff := fun c hc => by
        have e : bootM kb ib nc r now mt (wa (idleTA ib c) 3520#u64) = bwv c :=
          (tcbM (r := r) (now := now) (mt := mt) P hc (idleTA_val' hL hc) (K := 3520#u64) (by simp)).trans (by simp [tcbW])
        rw [bootS_mem P]
        show (bootM kb ib nc r now mt (affA (idleTA ib c))).val = c
        rw [show affA (idleTA ib c) = wa (idleTA ib c) 3520#u64 from rfl, e, bwv_val (by omega)]
      tsc := fun c hc => ((bootS_mem P _).trans ((boot_tcbSc (r := r) (now := now) (mt := mt) P hc (idleTA_val' hL hc)).1)).trans (idleSA_bwv hL hc)
      vcpu := fun c hc => (bootS_mem P _).trans <| (tcbM (r := r) (now := now) (mt := mt) P hc (idleTA_val' hL hc) (K := 3664#u64) (by simp)).trans
        (tcbW_zero (by simp [TZ]))
      runV := fun c hc => (bootS_mem P _).trans <| (tcbM (r := r) (now := now) (mt := mt) P hc (idleTA_val' hL hc) (K := 3672#u64) (by simp)).trans
        (tcbW_zero (by simp [TZ]))
      null := fun c hc i hi => by
        unfold tcbSlotsA at hi
        have ht := idleTA_val' hL hc
        refine capA_null ?_
        refine (bootS_mem P _).trans ?_
        show bootM kb ib nc r now mt _ = 0#u64
        rw [tcbV (r := r) (now := now) (mt := mt) P hc (o := i * 32) (by omega)
          (by rw [slotAddrA_val (by omega), ht])]
        exact tcbW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      rev := fun c hc i hi => by
        unfold tcbSlotsA at hi
        have ht := idleTA_val' hL hc
        have hv := slotAddrA_val (p := idleTA ib c) (i := i) (by omega)
        have e : bootM kb ib nc r now mt (wa (slotAddrA (specPtr (idleTA ib c)) (BitVec.ofNat 64 i)) 24#u64) = 0#u64 := by
          rw [tcbV (r := r) (now := now) (mt := mt) P hc (o := i * 32 + 24) (by omega)
            (by rw [wa_lit (show (24#u64 : U64).val = 24 from rfl) (by omega), hv, ht]; omega)]
          exact tcbW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        show ((bL.mem (bootS kb ib nc r now mt) (wa (slotAddrA (specPtr (idleTA ib c)) (BitVec.ofNat 64 i)) 24#u64) &&&
          281474976710656#u64) != 0#u64) = false
        rw [bootS_mem P]
        show ((bootM kb ib nc r now mt (wa (slotAddrA (specPtr (idleTA ib c)) (BitVec.ofNat 64 i)) 24#u64) &&&
          281474976710656#u64) != 0#u64) = false
        rw [e]; first | decide | rfl | simp
      scTcb := fun c hc => by
        have e : bootM kb ib nc r now mt (wa (idleSA ib c) 24#u64) = bwv (ib.val + c * 8192) :=
          (scM (r := r) (now := now) (mt := mt) P hc (idleSA_val' hL hc) (K := 24#u64) (by simp)).trans (by simp [scW])
        exact ((bootS_mem P _).trans e).trans (idleTA_bwv hL hc)
      irqSt := fun i hi => by
        have hk := P.kbw
        refine (bootS_mem P _).trans ?_
        show bootM kb ib nc r now mt _ = 0#u64
        rw [bootM_ks hk (o := 224 + 8 * i.val) (by omega) (by rw [irqWordA_val hk hi]; omega)]
        exact ksW_zero (by omega) (by omega)
      irqNull := fun i hi => by
        have hk := P.kbw
        refine capA_null ?_
        refine (bootS_mem P _).trans ?_
        show bootM kb ib nc r now mt _ = 0#u64
        rw [bootM_ks hk (o := 43232 + 32 * i.val) (by omega) (by rw [irqSlotA_val hk hi]; omega)]
        exact ksW_zero (by omega) (by omega)
      irqRev := fun i hi => by
        have hk := P.kbw
        have hv := irqSlotA_val hk hi
        have e : bootM kb ib nc r now mt (wa (irqSlotA kb i) 24#u64) = 0#u64 := by
          rw [bootM_ks hk (o := 43232 + 32 * i.val + 24) (by omega)
            (by rw [wa_lit (show (24#u64 : U64).val = 24 from rfl) (by omega), hv]; omega)]
          exact ksW_zero (by omega) (by omega)
        show ((bL.mem (bootS kb ib nc r now mt) (wa (irqSlotA kb i) 24#u64) &&& 281474976710656#u64) != 0#u64) = false
        rw [bootS_mem P]
        show ((bootM kb ib nc r now mt (wa (irqSlotA kb i) 24#u64) &&& 281474976710656#u64) != 0#u64) = false
        rw [e]; first | decide | rfl | simp
      cons := (bootS_mem P _).trans <| (nodeM (r := r) (now := now) (mt := mt) P hn (by simp [layout.node.CONSUMED])).trans (by
        rw [show layout.node.CONSUMED.val = 40 by simp [layout.node.CONSUMED]]
        exact nodeW_zero ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
      repr := (bootS_mem P _).trans <| (nodeM (r := r) (now := now) (mt := mt) P hn (by simp [layout.node.REPROGRAM])).trans (by
        rw [show layout.node.REPROGRAM.val = 56 by simp [layout.node.REPROGRAM]]; simp [nodeW])
      curD := by
        have hk := P.kbw
        refine (bootS_mem P _).trans ?_
        show bootM kb ib nc r now mt _ = _
        rw [bootM_ks P.kbw (o := 8) (by omega) (wa_lit (show (8#u64 : U64).val = 8 from rfl) (by omega))]
        unfold ksW
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      domT := by
        have hk := P.kbw
        refine (bootS_mem P _).trans ?_
        show bootM kb ib nc r now mt _ = _
        rw [bootM_ks P.kbw (o := 16) (by omega) (wa_lit (show (16#u64 : U64).val = 16 from rfl) (by omega))]
        unfold ksW
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      prio := fun c hc =>
        (bootS_mem P _).trans <| (tcbM (r := r) (now := now) (mt := mt) P hc (idleTA_val' hL hc) (K := 3448#u64) (by simp)).trans
          (tcbW_zero (by simp [TZ]))
      dom := fun c hc =>
        (bootS_mem P _).trans <| (tcbM (r := r) (now := now) (mt := mt) P hc (idleTA_val' hL hc) (K := 3432#u64) (by simp)).trans
          (tcbW_zero (by simp [TZ]))
      rmax := fun c hc =>
        (bootS_mem P _).trans <| (scM (r := r) (now := now) (mt := mt) P hc (idleSA_val' hL hc) (K := 72#u64) (by simp)).trans
          (by simp [scW])
      asid := fun hi hh => (bootS_mem P _).trans (boot_asidW P hh) }

/-- **`jbootA` at `w0`** (module docstring): `JAtZAX ∧ SInvXA` at A64-Boot's boot state, with the arch relation at
boot `hAR` [P]. -/
theorem jbootA_w0 {A : Type} (AR : A → HwRootA → Prop) {a : A} (P : BootLay kb ib nc)
    (hsc : 18446603336221208576 < ib.val ∨ ib.val + nc * 8192 ≤ 18446603336221208576)
    (hsk : 18446603336221208576 < kb.val ∨ kb.val + 788736 ≤ 18446603336221208576) (hAR : AR a bootHwA) :
    JAtZAX (L := bL) AR (bootZA kb ib nc) (bootS kb ib nc r now mt) a (bootSA kb ib nc now mt) (bootMA ib nc) ∧
      SInvXA (bootSA kb ib nc now mt) (bootMA ib nc) nc :=
  jbootA AR (bootLayA_of P hsc) (bootWordsA_w0 P hsc hsk) hAR

/-- **`jbootA` at A64-Boot's concrete witness** (`kb = PPTR_BASE + 2^30`, `ib = PPTR_BASE + 2^31`, 128 cores; any `r`, `now`, `mt`). -/
theorem jbootA_w0_ex {A : Type} (AR : A → HwRootA → Prop) {a : A} (hAR : AR a bootHwA) :
    JAtZAX (L := bL) AR (bootZA 18446603337294938112#u64 18446603338368679936#u64 128) (bootS 18446603337294938112#u64 18446603338368679936#u64 128 r now mt)
      a (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) (bootMA 18446603338368679936#u64 128) ∧
      SInvXA (bootSA 18446603337294938112#u64 18446603338368679936#u64 128 now mt) (bootMA 18446603338368679936#u64 128) 128 := by
  have hi : (18446603338368679936#u64 : U64).val = 18446603338368679936 := by simp
  have hk : (18446603337294938112#u64 : U64).val = 18446603337294938112 := by simp
  exact jbootA_w0 AR bootLayC_ex (Or.inl (by rw [hi]; omega)) (Or.inl (by rw [hk]; omega)) hAR

/-! ## The P3 boot ghosts are P1's -/

/-- The boot TCBs are `bootH`'s. -/
theorem bootTA_eq (hL : BootLayA ib nc) : bootTA ib nc = (bootH kb ib nc).tcbs := by
  ext t
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact bootH_tcb ⟨c, hc, idleTA_val' hL hc⟩
  · intro ht
    obtain ⟨c, hc, e⟩ := bootH_tcbs ht
    exact ⟨c, hc, UScalar.eq_of_val_eq (by rw [e, idleTA_val' hL hc])⟩

/-- (gen 3, with `JEntA.scs`) The boot SCs are `bootH`'s. -/
theorem bootCA_eq (hL : BootLayA ib nc) : bootCA ib nc = (bootH kb ib nc).scs := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨8, ?_⟩
    have hT : ¬ IdleT ib nc (idleSA ib c) := by
      rintro ⟨d, hd, e⟩; rw [idleSA_val' hL hc] at e; omega
    have hS : IdleS ib nc (idleSA ib c) := ⟨c, hc, idleSA_val' hL hc⟩
    simp only [bootH, hT, hS, ↓reduceIte]
  · rintro ⟨z, hz⟩
    rcases bootH_some hz with ⟨-, e⟩ | ⟨⟨c, hc, e⟩, -⟩ | ⟨e, -⟩
    · cases e
    · exact ⟨c, hc, UScalar.eq_of_val_eq (by rw [e, idleSA_val' hL hc])⟩
    · cases e

/-- The slots of the boot typed heap are A64 P1's `bootOS kb ib nc` (gen 6, A64-Boot gen 6: `bootOS` now holds the
idle TCBs' slots and the 5376 IRQ-node slots, closing gen 3's q3; `slotAddrA` is `slotIdx`). -/
theorem bootOS_eq (hL : BootLayA ib nc) (hK : BootKsA kb ib nc) :
    {a | IsSlotA (bootThA kb ib nc) a} = bootOS kb ib nc := by
  have hw := hL.fit
  ext x
  constructor
  · rintro ⟨p, ⟨r, hr, i, hi, rfl⟩ | ⟨ht, i, hi, rfl⟩⟩
    · rcases bootTh_loc hL hK hr with ⟨-, -, -, -, e, -⟩ | ⟨hn, -, -, -, e, -⟩
      · cases e
      · cases e
        obtain rfl : i = 0 := by simpa using hi
        rw [slotAddrA_zero]
        exact Or.inr hn
    · obtain ⟨c, hc, rfl⟩ := bootThA_tcb hL hK ht
      unfold tcbSlotsA at hi
      have ht' := idleTA_val' hL hc
      refine Or.inl ⟨idleTA ib c, ⟨c, hc, ht'⟩, bwv i, by rw [bwv_val (by omega)]; exact hi, ?_⟩
      apply UScalar.eq_of_val_eq
      rw [slotAddrA_val (by omega), slotIdx_val (by omega) (by rw [bwv_val (by omega)]; exact hi),
        bwv_val (by omega)]
  · rintro (⟨t, ⟨c, hc, e⟩, i, hi, rfl⟩ | (hn : IrqNodeA kb x))
    · have ht : t = idleTA ib c := UScalar.eq_of_val_eq (by rw [e, idleTA_val' hL hc])
      subst ht
      refine ⟨idleTA ib c, Or.inr ⟨if_pos ⟨c, hc, rfl⟩, i.val, by unfold tcbSlotsA; exact hi, ?_⟩⟩
      apply UScalar.eq_of_val_eq
      rw [slotAddrA_val (by omega), slotIdx_val (by omega) hi]
    · refine ⟨x, Or.inl ⟨0, ?_, 0, by norm_num, (slotAddrA_zero x).symm⟩⟩
      unfold bootThA
      rw [if_neg (irqN_notT hL hK hn), if_pos hn]

end

end

end Fl4ProofsA64.P3
