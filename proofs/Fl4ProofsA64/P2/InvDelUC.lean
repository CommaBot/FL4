-- GENERATED from Fl4Proofs/P2/InvDelU.lean by port_p2_a64.py (do not edit; rerun the script)
/-
# P2 (line stpost, generation 14): the uncut CNodeDelete path (truncated Deletes included) over the user-word sets

Truncated Deletes (`length < 2`) are accepted by `localinv.plan`; their error reply writes the caller's IPC buffer.
Instead of cutting them (`InvLen`, gen 13; `InvQL` / `inv_pathsKF` stay), the path is stated over slhuf's
user-word read / write sets `InvCMRS` / `InvCMWS` (`P2/InvCMSets.lean`, shared with the Copy / Mint path), at the
canonical `Q := InvQF` (shape unchanged):

* `InvUAccW`, `InvURoAccW` [W], `invU_pathObl`, `invU_pathSide`, `invU_readOnce`, `inv_localPathU`,
  `inv_pathsKDelU`: slhuf gen 9's `InvCMAccW` / `InvCMRoAccW` / `invCM_*` / `inv_localPathCM` / `inv_pathsKCM`,
  renamed (the declining-side premises over `IoRS` carry over by `alt_cm_io`; `onceU_monoR`);
* `InvBlkUW2` (the decode block on `guard st (InvCMRS s) (InvCMWS s)`, with the cap / length hypotheses),
  `invUAccW_of2`, **`invBlkUW2_of`**: both arms proved — `length ≥ 2` by `delAcc` / `delFin`, `length < 2` by
  `truncAcc` / `truncFin` (`InvTrunc`, [J] `InvBufJ`);
* `gdr_sub`, `InvBlkGdUW2` (the decode block on `gd st (InvCMRS s) (PWs …)`), **`invBlkGdUW2_of`**,
  **`invMoveW_ofU`** (`move`: the user-word write of a truncated run passes `PW` as a non-deciding aligned word);
* **`inv_pathsKFU`** / `inv_pathsKFU_startAt`: the path at `Q := InvQF`, `acc` / `move` / `dec_alt` /
  `read_aligned` / `hSeen` / `hps` discharged. Premises: `hA`, [P] `hm`, [J] `hvs : InvVsJ`, [J] `hcdt : InvCdtJ`,
  [J] `hz`, [J] `hbuf : InvBufJ` (at `Pre`), [J] `huf`, `hpz` ([P] IsProgOn ∧ [W] NoZero ∧ [W] InvRoW ∧
  [W] `InvURoAccW`: `ReadOnce` of accepting runs, which now read a user word when truncated).

No existing statement changes; no `kernel_entry_reach*` is touched.

AArch64 copy (P2-A64I gen 4, `xtask/scripts/port_p2_a64.py`): x86_64's P3 bundle `SlJAt K` is the P2 structure
`InvJA K` ([J], `P2/InvJA.lean`); a line `-- a64: not ported` / `-- a64: dropped` marks a declaration left out; the
message registers `R10` / `R8` / `R9` / `R15` are `X2` / `X3` / `X4` / `X5`; the CNode labels are AArch64's (x86_64's minus 4);
the prefix writes `NEXT_IP - 4`; the P3 cap-encoding facts are A64 P1 `CapRt`'s; other deltas are marked `-- a64:`.
-/
import Fl4ProofsA64.P2.InvCMSets
import Fl4ProofsA64.P2.InvMove
import Fl4ProofsA64.P2.InvTruncU  -- a64: x86_64 P2.InvTrunc
open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P2.PathObl
open fl4_core_a64 Fl4ProofsA64.P1
open Fl4ProofsA64.P2.OwnMap (KLayout InNode InW fld own region RegionOK GateField TimerField NullOrFrame TcbSlot
  oAFFINITY)
open Fl4ProofsA64.P2.E2E (Once ReadOnce)

/-! ## The premises (slhuf's Copy / Mint shape) -/

section prem
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

/-- [W] **`acc`** of the uncut CNodeDelete path (as slhuf's Copy / Mint): an accepted run on the store guarded to `InvCMRS s` / `InvCMWS s` ends
as the real one. -/
def InvUAccW (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A) (number : I64)
    (p : localinv.Plan) (K : KLayout) (Locks : S → U64 → Prop) (P : S → Prop) : Prop :=
  ∀ s a s1 a1, P s → syscall.handle_invocation_local st ar s a number p = ok (true, s1, a1) →
    syscall.handle_invocation_local (guard st (InvCMRS (st := st) K Locks s) (InvCMWS (st := st) K Locks s)) ar s a
      number p = ok (true, s1, a1)


/-- [W] **`ReadOnce` at accepting entries**, of the tree `q`, for `InvCMRS`: along the run from every alternative
each user word (the caller's buffer words `buf + 40`, `buf + 48`, `buf + 56`) is read at most once and not after
a user write of it. -/
def InvURoAccW (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A) (number : I64)
    (p : localinv.Plan) (K : KLayout) (Locks : S → U64 → Prop) (m0 : U64 → U64) (q : SProg Bool)
    (P : S → Prop) : Prop :=
  ∀ s s' a r, P s → (∃ s1 a1, syscall.handle_invocation_local st ar s a number p = ok (true, s1, a1)) →
    Alt st (InvCMRS (st := st) K Locks s) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user) s s' →
    interp st ar q s' a = ok r → Once st ar (InvCMRS (st := st) K Locks s) (· ∈ K.user) ∅ ∅ q s' a



variable {K : KLayout} {Locks : S → U64 → Prop}

/-- [W] (stpost gen 14) **The decode block on the store guarded to the user-word sets** (`InvBlkW2` on
`guard st (InvCMRS s) (InvCMWS s)`, `FinOK` with read set `IoRS s` and write set `InvCMWS s`). Proved for the
uncut CNodeDelete arm by `invBlkUW2_of`. -/
def InvBlkUW2 (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A) (p : localinv.Plan)
    (K : KLayout) (Locks : S → U64 → Prop) (P : S → Prop) : Prop :=
  ∀ s (a : A) info nx s1 s2 a1 buf length cap, P s → msg.msg_info st s (L.curW s) = ok info →
    InvChk st ar s a (L.curW s) p nx s1 s2 a1 →
    (if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length) else ok info.length) = ok length →
      obj.Slot.cap st p.slot s2 = ok cap →
    ∀ y, syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y →
      syscall.decode_invocation (guard st (InvCMRS (st := st) K Locks s) (InvCMWS (st := st) K Locks s)) ar s2 a1
          info.label length p.slot cap true true true false buf p.extra = ok y ∧
      ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
        invRep (guard st (InvCMRS (st := st) K Locks s) (InvCMWS (st := st) K Locks s)) (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
        z.2.2 = core.result.Result.Ok () ∧
        FinOK (L := L) (guard st (InvCMRS (st := st) K Locks s) (InvCMWS (st := st) K Locks s))
          (IoRS (st := st) K Locks s) (InvCMWS (st := st) K Locks s) ar s z.1 z.2.1

/-- [W] (stpost gen 14) **The decode block on p2sl's checked store with slot `CAP0` writes, reading the user-word
set** `gd st (InvCMRS s) (PWs …)`. Proved for the uncut arm by `invBlkGdUW2_of`. -/
def InvBlkGdUW2 (st : machine.Store S) [L : LawfulStore st] {A : Type} (ar : machine.Arch A) (p : localinv.Plan)
    (K : KLayout) (Locks : S → U64 → Prop) (P : S → Prop) : Prop :=
  ∀ s (a : A) info nx s1 s2 a1 buf length cap, P s → msg.msg_info st s (L.curW s) = ok info →
    InvChk st ar s a (L.curW s) p nx s1 s2 a1 →
    (if info.length > msg.N_MSG_REGISTERS then (if buf = 0#u64 then ok msg.N_MSG_REGISTERS else ok info.length) else ok info.length) = ok length →
      obj.Slot.cap st p.slot s2 = ok cap →
    ∀ y, syscall.decode_invocation st ar s2 a1 info.label length p.slot cap true true true false buf p.extra = ok y →
      syscall.decode_invocation (gd st (InvCMRS (st := st) K Locks s) (OwnMap.PWs (L := L) K (L.cpu s) (Locks s) (L.mem s))) ar s2 a1
          info.label length p.slot cap true true true false buf p.extra = ok y ∧
      ∀ z, invRep st (L.curW s) y.2.1 y.2.2 y.1 = ok z →
        invRep (gd st (InvCMRS (st := st) K Locks s) (OwnMap.PWs (L := L) K (L.cpu s) (Locks s) (L.mem s))) (L.curW s) y.2.1 y.2.2 y.1 = ok z ∧
        z.2.2 = core.result.Result.Ok () ∧
        FinOK (L := L) (gd st (InvCMRS (st := st) K Locks s) (OwnMap.PWs (L := L) K (L.cpu s) (Locks s) (L.mem s)))
          (IoRS (st := st) K Locks s) (WAll (OwnMap.PWs (L := L) K (L.cpu s) (Locks s) (L.mem s))) ar s z.1 z.2.1

/-- The checked store reading `R` reads every word of a smaller `R'` as `st`. -/
theorem gdr_sub {R R' : U64 → Prop} {Pw : S → U64 → U64 → Prop} (h : ∀ y, R' y → R y) :
    GRd (gd st R Pw) st R' where
  read hy s := (GRd.gd st R Pw).read (h _ hy) s
  read_pair hy h8 s := (GRd.gd st R Pw).read_pair (h _ hy) (h _ h8) s
  ks_base := rfl
  cur_cpu := rfl
  frame_masks := rfl

end prem

/-! ## `acc` and `move` from the decode blocks -/

section acc
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop}

/-- (stpost gen 14) **`InvUAccW` from the decode block** (`inv_acc_gen2` on `guard st (InvCMRS s) (InvCMWS s)`). -/
theorem invUAccW_of2 {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64} {p : localinv.Plan}
    {P : S → Prop} (hPE : ∀ s, P s → IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hSeen : ∀ s, P s → ∀ x, SeenW p x → IoRS (st := st) K Locks s x)
    (hps : ∀ s, P s → IoRS (st := st) K Locks s p.slot ∧
      IoRS (st := st) K Locks s (core.num.U64.wrapping_add p.slot 8#u64))
    (hblk : InvBlkUW2 st ar p K Locks P) :
    InvUAccW st ar number p K Locks P := fun s a _ _ hE h => by
  haveI : GRd (guard st (InvCMRS (st := st) K Locks s) (InvCMWS (st := st) K Locks s)) st
      (IoRS (st := st) K Locks s) := grd_sub (fun _ hy => ioRS_cm hy)
  exact inv_acc_gen2 (W := InvCMWS (st := st) K Locks s) hA (hPE s hE)
    (((hPE s hE).ioWr (Locks := Locks)).mono (fun _ hy => ioWS_cm hy)) (hSeen s hE) (hps s hE)
    (fun info nx s1 s2 a1 buf length cap emi hc hl hk => hblk s a info nx s1 s2 a1 buf length cap hE emi hc hl hk) h

/-- (stpost gen 14) **`InvMoveW` from the decode block on `gd st (InvCMRS s) (PWs …)`** (`invMoveW_of2` with the
user-word read set). -/
theorem invMoveW_ofU {A : Type} {ar : machine.Arch A} (hA : P0.ArchTotal ar) {number : I64} {p : localinv.Plan}
    {m0 : U64 → U64} {P : S → Prop} (hK : ∀ s, P s → RegionOK K) (hU : ∀ s, P s → E2E.UserOK K)
    (hLA : ∀ s, P s → IoLayA K) (hPE : ∀ s, P s → IoPre st K T Cs Ω H Sg Rp Scs Nt Z Ac s)
    (hSeen : ∀ s, P s → ∀ x, SeenW p x → IoRS (st := st) K Locks s x)
    (hps : ∀ s, P s → IoRS (st := st) K Locks s p.slot ∧
      IoRS (st := st) K Locks s (core.num.U64.wrapping_add p.slot 8#u64))
    (hmA : ∀ s, P s → ∀ d, K.heap d = some .tcb → m0 (fld d OwnMap.oAFFINITY) = L.mem s (fld d OwnMap.oAFFINITY))
    {q : SProg Bool}
    (hp : IsProgOn (fun m s a => syscall.handle_invocation_local m ar s a number p) ar st
      (AltOf st P (IoRS (st := st) K Locks) (OwnMap.cls K) (OwnMap.ko K m0) (· ∈ K.user)) q)
    (hblk : InvBlkGdUW2 st ar p K Locks P) :
    InvMoveW st ar number p K Locks m0 P := by
  intro s a s1 a1 hE h
  haveI : GRd (gd st (InvCMRS (st := st) K Locks s) (OwnMap.PWs (L := L) K (L.cpu s) (Locks s) (L.mem s))) st
      (IoRS (st := st) K Locks s) := gdr_sub (fun _ hy => ioRS_cm hy)
  have hg := inv_acc_gen2 (gS := (gd st (InvCMRS (st := st) K Locks s) (OwnMap.PWs (L := L) K (L.cpu s) (Locks s) (L.mem s))))
    hA (hPE s hE) (mvWrS (hPE s hE) (hK s hE) (hLA s hE)) (hSeen s hE) (hps s hE)
    (fun info nx s1 s2 a1 buf length cap emi hc hl hk => hblk s a info nx s1 s2 a1 buf length cap hE emi hc hl hk) h
  rw [inv_hp hp (Narrow.gd _ _ _) (AltOf.pre hE) a] at hg
  rw [inv_hp hp (Narrow.mguard _ _) (AltOf.pre hE) a]
  exact OwnMap.run_gds_mguard (hK s hE) (hU s hE) (hmA s hE) q hg

end acc

/-! ## Both arms of the uncut decode block -/

section arm
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]

-- a64: not ported invBlkUW2_of

-- a64: not ported invBlkGdUW2_of

end arm

/-! ## The path (slhuf's assembly, renamed) -/

/-! ## The path -/

section path
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {T Cs Ω Sg Rp Scs Nt Ac : Set U64} {H : Heap} {Z : U64 → Nat} {K : KLayout}
variable {Locks : S → U64 → Prop} {m0 : U64 → U64}
variable {A : Type} {ar : machine.Arch A} {number : I64} {p : localinv.Plan}

-- a64: not ported invU_pathObl

-- a64: not ported invU_pathSide

-- a64: not ported invU_readOnce

-- a64: not ported inv_localPathU

end path



section paths
variable {S : Type} {st : machine.Store S} [L : LawfulStore st]
variable {Cs Ω Sg Ac : Set U64} {Locks : S → U64 → Prop}
variable {A : Type}

-- a64: not ported inv_pathsKDelU


-- a64: not ported inv_pathsKFU

end paths

end Fl4ProofsA64.P2.PathObl
