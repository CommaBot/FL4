/-
P3 (AArch64, A64-P3 Stage 4, line tcbregw): **the bridge between the WriteRegisters loops' exact register prefix
(`tcbWritePrefixA`, Tcb level) and the abstract register body (`tcbWriteRegisters_userA`, user-context fold)**.

* **`tcbWriteTcb_eqA`**: the frame prefix, the GP prefix and the `FaultIP -> NextIP` copy of the loops are the TCB
  `tcbWriteRegisters_userA` produces, when the abstract `values` are the argument words `2 ..` of the snapshot.

No named premise. New module.
-/
import Fl4ProofsA64.P3.TcbWriteViewA

open Aeneas Aeneas.Std Result

namespace Fl4ProofsA64.P3
open Fl4SpecA64

noncomputable section

/-- The (register, raw word) pairs of the first `n` writes of one loop. -/
def wrPairsA (rs : List Register) (off : Nat) (arg : Nat → Word) (n : Nat) : List (Register × Word) :=
  (List.range n).map fun k => (rs.getD k .faultIP, arg (k + off))

/-- Apply sanitised register writes to a TCB, in order. -/
def wrFoldA (g : Bool) (l : List (Register × Word)) (x : Tcb) : Tcb :=
  l.foldl (fun x p => Notif.setReg x p.1 (fl4SanitiseRegister g p.1 p.2)) x

theorem tcbWritePrefixA_eq_foldA (g : Bool) (rs : List Register) (off : Nat) (arg : Nat → Word) (x : Tcb)
    (n : Nat) : tcbWritePrefixA g rs off arg x n = wrFoldA g (wrPairsA rs off arg n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tcbWritePrefixA, ih]
    simp only [wrPairsA, wrFoldA, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]

/-- The user context after sanitised register writes, in order. -/
def wrCtxA (g : Bool) (l : List (Register × Word)) (uc : UserContext) : UserContext :=
  l.foldl (fun c rv => Notif.setRegUc c rv.1 (fl4SanitiseRegister g rv.1 rv.2)) uc

theorem wrFold_ctxA (g : Bool) (l : List (Register × Word)) (x : Tcb) :
    wrFoldA g l x =
      { x with tcbArch := archTcbContextSet (wrCtxA g l (archTcbContextGet x.tcbArch)) x.tcbArch } := by
  induction l generalizing x with
  | nil => cases x; rfl
  | cons p l ih =>
    simp only [wrFoldA, wrCtxA, List.foldl_cons] at ih ⊢
    rw [ih]
    rfl

theorem wrPairs_zipA (args : Nat → Word) (c : Nat) :
    wrPairsA frameRegisters 2 args (min 17 c) ++ wrPairsA gpRegisters 19 args (min 19 (c - 17)) =
      (frameRegisters ++ gpRegisters).zip ((List.range c).map fun i => args (i + 2)) := by
  have hf : frameRegisters.length = 17 := rfl
  have hg : gpRegisters.length = 19 := rfl
  apply List.ext_getElem
  · simp only [wrPairsA, List.length_append, List.length_map, List.length_range, List.length_zip, hf, hg]
    omega
  · intro i h1 h2
    have hlen1 : i < min 17 c + min 19 (c - 17) := by simpa [wrPairsA] using h1
    by_cases hi : i < 17
    · have hm : i < min 17 c := by omega
      have hmf : i < frameRegisters.length := by omega
      simp only [List.getElem_append, wrPairsA, List.length_map, List.length_range, List.getElem_map,
        List.getElem_range, List.getElem_zip, dif_pos hm, dif_pos hmf]
      rw [List.getD_eq_getElem _ _ hmf]
    · have hm : ¬ i < min 17 c := by omega
      have hmf : ¬ i < frameRegisters.length := by omega
      have e : min 17 c = frameRegisters.length := by omega
      have hj : i - frameRegisters.length < gpRegisters.length := by omega
      simp only [List.getElem_append, wrPairsA, List.length_map, List.length_range, List.getElem_map,
        List.getElem_range, List.getElem_zip, dif_neg hm, dif_neg hmf, e]
      rw [List.getD_eq_getElem _ _ hj]
      refine Prod.ext rfl ?_
      show args (i - frameRegisters.length + 19) = args (i + 2)
      congr 1
      omega

/-- The destination TCB after the two loops and the `NextIP` copy (the loops' exact register prefix). -/
def writeRegsTcbA (g : Bool) (args : Nat → Word) (y : Tcb) (count : Nat) : Tcb :=
  let gp := tcbWritePrefixA g gpRegisters 19 args (tcbWritePrefixA g frameRegisters 2 args y
    (min frameRegisters.length count)) (min gpRegisters.length (count - 17))
  Notif.setReg gp .nextIP (gp.tcbArch.tcbContext.userRegs .faultIP)

theorem writeRegsTcbA_arch (g : Bool) (args : Nat → Word) (y : Tcb) (count : Nat) :
    writeRegsTcbA g args y count = { y with tcbArch := (writeRegsTcbA g args y count).tcbArch } := by
  unfold writeRegsTcbA
  simp only [tcbWritePrefixA_eq_foldA, wrFold_ctxA]
  rfl

theorem writeRegsTcbA_vcpu (g : Bool) (args : Nat → Word) (y : Tcb) (count : Nat) :
    (writeRegsTcbA g args y count).tcbArch.tcbVcpu = y.tcbArch.tcbVcpu := by
  unfold writeRegsTcbA
  simp only [tcbWritePrefixA_eq_foldA, wrFold_ctxA]
  rfl

theorem writeRegsTcbA_state (g : Bool) (args : Nat → Word) (y : Tcb) (count : Nat) :
    (writeRegsTcbA g args y count).tcbState = y.tcbState := by
  unfold writeRegsTcbA
  simp only [tcbWritePrefixA_eq_foldA, wrFold_ctxA]
  rfl

/-- The frame prefix, the GP prefix and the `FaultIP -> NextIP` copy of the loops (run with the clamped count `c'`)
are the abstract register body's TCB (`tcbWriteRegisters_userA`) for the argument words `2 ..` of the snapshot `args`
(`c` words, `c' = min 36 c`). -/
theorem writeRegsTcbA_eq (g : Bool) (args : Nat → Word) (x : Tcb) (c c' : Nat)
    (h1 : min 17 c' = min 17 c) (h2 : min 19 (c' - 17) = min 19 (c - 17)) :
    let values := (List.range c).map fun i => args (i + 2)
    let written := tcbWrittenContextA g (frameRegisters ++ gpRegisters) values (archTcbContextGet x.tcbArch)
    writeRegsTcbA g args x c' =
      { x with tcbArch := archTcbContextSet (Notif.setRegUc written .nextIP (written.userRegs .faultIP)) x.tcbArch } := by
  intro values written
  have hf : frameRegisters.length = 17 := rfl
  have hg : gpRegisters.length = 19 := rfl
  unfold writeRegsTcbA
  simp only [hf, hg, h1, h2]
  set gp := tcbWritePrefixA g gpRegisters 19 args (tcbWritePrefixA g frameRegisters 2 args x (min 17 c))
    (min 19 (c - 17)) with hgp
  have e1 : gp = wrFoldA g (wrPairsA frameRegisters 2 args (min 17 c) ++ wrPairsA gpRegisters 19 args (min 19 (c - 17))) x := by
    simp only [hgp, tcbWritePrefixA_eq_foldA, wrFoldA, List.foldl_append]
  rw [wrPairs_zipA] at e1
  have e2 : gp = { x with tcbArch := archTcbContextSet written x.tcbArch } := by
    rw [e1, wrFold_ctxA]
    rfl
  rw [e2]
  rfl

end

end Fl4ProofsA64.P3
