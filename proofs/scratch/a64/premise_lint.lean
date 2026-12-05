import Fl4ProofsA64
import Lean
open Lean Meta Elab Command

/-!
Premise-shape linter (F5 prep). Run as an untracked scratch file against a built `Fl4ProofsA64`:
  cd proofs && lake env lean <this file>

For every top theorem (`PLint.isTop`, extensible via `PLint.extraTops`), each hypothesis type is unfolded through
`structure` fields and `Fl4ProofsA64` Prop-`def`s (`PLint.maxDepth`), and every `∀` binder over a store `S`, an arch
state `A` or a spec `State` is reported with a verdict:
* `guarded`: some antecedent of the `∀` is a *run* (an `Eq` with an `ok …` / `(…, False)` side, or a `∈` membership)
  that mentions the binder;
* `unguarded`: the binder occurs only in relations (`JStage3A …`, `A64RelS3 …`) or not in any antecedent run;
* `state-independent`: the binder is not used.
The check is per binder: `∀ s1 a1 σ1, fl4UpdateTimestamp σ = ({((), σ1)}, False) → JStage3A … s1 a1 σ1 → …` guards `σ1`
but leaves `s1` and `a1` unguarded. Over-reports by design.
-/

namespace PLint

def maxDepth : Nat := 3

/-- Extend with further top theorem names. -/
def extraTops : List Name :=
  [`Fl4ProofsA64.P3.interrupt_serviceA, `Fl4ProofsA64.P3.afterPreemptA, `Fl4ProofsA64.P3.hPre_ofA,
   `Fl4ProofsA64.P3.syscallFront_refinesA,
   `Fl4ProofsA64.P3.JSyscallA.ptUnmapBodyA, `Fl4ProofsA64.P3.JSyscallA.ptUnmap_runA]

def isTop (n : Name) : Bool :=
  let s := n.getString!
  (`Fl4ProofsA64).isPrefixOf n && !(n.components.any (·.toString == "Wit")) &&
  (s.startsWith "kernelEntry" || (s.startsWith "syscall" && s.endsWith "_refinesA") || s.endsWith "_recGA" ||
   n == `Fl4ProofsA64.P3.JSyscallA.dispatchA || extraTops.contains n)

/-- Relations: never unfolded (they are records, not premises about runs). -/
def skipNames : List Name :=
  [`Fl4ProofsA64.P3.JStage3A, `Fl4ProofsA64.P3.JSyscallA, `Fl4ProofsA64.P3.JStage3EntryA, `Fl4ProofsA64.P3.JStage3QA,
   `Fl4ProofsA64.P3.A64RelS3, `Fl4ProofsA64.P3.A64RelS3at, `Fl4ProofsA64.P3.A64RelS3fx, `Fl4ProofsA64.P3.A64RelPS3, `Fl4ProofsA64.P3.A64RelES3, `Fl4ProofsA64.P3.A64RelRS3,
   `Fl4ProofsA64.P3.JAtZAX, `Fl4ProofsA64.P3.RecvPreA]

/-- An antecedent that is a relation on a record (`JStage3A …` and friends) mentioning `x`. -/
def isRecordRelOn (x : FVarId) (c : Expr) : Bool :=
  c.containsFVar x &&
  (match c.getAppFn with
   | .const n _ => skipNames.contains n
   | _ => false)

def isStateTy (stateFVars : Array FVarId) (t : Expr) : Bool :=
  match t with
  | .fvar id => stateFVars.contains id
  | _ =>
    match t.getAppFn with
    | .const n _ => n.getString! == "State" && ((`Fl4SpecA64).isPrefixOf n || (`Fl4Spec).isPrefixOf n)
    | _ => false

partial def conjuncts (e : Expr) : Array Expr :=
  if e.isAppOfArity ``And 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1) else #[e]

def isOkApp (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => n.getString! == "ok"
  | _ => false

def isSpecRunPair (e : Expr) : Bool :=
  e.isAppOfArity ``Prod.mk 4 &&
    (match (e.getArg! 3).getAppFn with | .const n _ => n == ``False | _ => false)

/-- An antecedent that is a *run* mentioning `x`. -/
def isRunOn (x : FVarId) (c : Expr) : Bool :=
  c.containsFVar x &&
  (match c.getAppFn with
   | .const n _ =>
     if n == ``Eq then
       let a := c.getArg! 1
       let b := c.getArg! 2
       isOkApp a || isOkApp b || isSpecRunPair a || isSpecRunPair b
     else n == ``Membership.mem
   | _ => false)

structure Ctx where
  stateFVars : Array FVarId
  thm : Name

abbrev Out := IO.Ref (Array String)

def ppT (e : Expr) : MetaM String := do
  let s := toString (← ppExpr e)
  let s := s.replace "\n" " "
  return if s.length > 90 then String.mk (s.toList.take 90) ++ "…" else s

mutual
partial def walk (ctx : Ctx) (out : Out) (path : String) (e : Expr) (depth : Nat) : MetaM Unit := do
  match e with
  | .forallE .. =>
    forallTelescope e fun xs body => do
      let tys ← xs.mapM fun x => inferType x
      for i in [0:xs.size] do
        let x := xs[i]!
        if isStateTy ctx.stateFVars tys[i]! && !(← x.fvarId!.getUserName).hasMacroScopes then
          let id := x.fvarId!
          let mut used := body.containsFVar id
          let mut guarded := false
          let mut recRel := false
          for j in [i+1:xs.size] do
            if tys[j]!.containsFVar id then used := true
            for c in conjuncts tys[j]! do
              if isRunOn id c then guarded := true
              if isRecordRelOn id c then recRel := true
          let isWp := match body.getAppFn with | .const n _ => n.getString! == "spec" && n.getPrefix.getString! == "WP" | _ => false
          let verdict := if !used then "state-independent" else if guarded then "guarded"
            else if recRel then "UNGUARDED(record)" else if isWp then "UNGUARDED(wp)" else "UNGUARDED"
          let nm ← x.fvarId!.getUserName
          let tp ← ppT tys[i]!
          out.modify (·.push s!"{ctx.thm} | {path} | ∀ {nm} : {tp} | {verdict}")
      for i in [0:xs.size] do
        let nm ← xs[i]!.fvarId!.getUserName
        walk ctx out s!"{path}/{nm}" tys[i]! depth
      walk ctx out path body depth
  | .app .. =>
    match e.getAppFn with
    | .const n us =>
      if n == ``And || n == ``Or || n == ``Iff || n == ``Not then
        for a in e.getAppArgs do walk ctx out path a depth
      else if n == ``Exists then
        match e.getArg! 1 with
        | .lam .. => lambdaTelescope (e.getArg! 1) fun _ b => walk ctx out path b depth
        | _ => pure ()
      else if depth < maxDepth && (`Fl4ProofsA64).isPrefixOf n && !skipNames.contains n && n.getString! != "LawfulStore" then
        let env ← getEnv
        if isStructure env n then
          let ci := getStructureCtor env n
          let params := e.getAppArgs.extract 0 ci.numParams
          let t ← inferType (mkAppN (mkConst ci.name us) params)
          forallTelescope t fun fs _ => do
            for f in fs do
              let nm ← f.fvarId!.getUserName
              walk ctx out s!"{path}.{nm}" (← inferType f) (depth + 1)
        else
          let ci ← getConstInfo n
          if ci.isDefinition then
            -- only Prop-valued defs
            let ty ← inferType e
            if ty.isProp then
              if let some e' ← unfoldDefinition? e then
                walk ctx out s!"{path}⟨{n.getString!}⟩" e' (depth + 1)
    | _ => pure ()
  | _ => pure ()
end

def lintTop (n : Name) (out : Out) : MetaM Unit := do
  let ci ← getConstInfo n
  forallTelescope ci.type fun xs _ => do
    let mut sf : Array FVarId := #[]
    for x in xs do
      let t ← inferType x
      let nm ← x.fvarId!.getUserName
      if t.isSort && (nm == `S || nm == `A) then sf := sf.push x.fvarId!
    let ctx : Ctx := { stateFVars := sf, thm := n }
    for x in xs do
      let t ← inferType x
      if t.isSort then continue
      let nm ← x.fvarId!.getUserName
      try walk ctx out s!"{nm}" t 0
      catch ex => out.modify (·.push s!"{n} | {nm} | ERROR {← ex.toMessageData.toString}")

end PLint

open PLint in
run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let out : Out ← IO.mkRef #[]
  let mut tops : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if ci.isTheorem && isTop n then tops := tops.push n
  tops := tops.qsort Name.lt
  for n in tops do
    out.modify (·.push s!"{n} | TOP | scanned | top")
    lintTop n out
  let lines := (← out.get).qsort (· < ·)
  let nUn := (lines.filter (·.endsWith "UNGUARDED")).size
  let nWp := (lines.filter (·.endsWith "UNGUARDED(wp)")).size
  let nRec := (lines.filter (·.endsWith "UNGUARDED(record)")).size
  let nG := (lines.filter (·.endsWith "| guarded")).size
  let nI := (lines.filter (·.endsWith "state-independent")).size
  logInfo m!"premise-lint: {tops.size} tops, {lines.size} lines, UNGUARDED {nUn}, UNGUARDED(wp) {nWp}, UNGUARDED(record) {nRec}, guarded {nG}, state-independent {nI}"
  for t in tops do logInfo m!"top {t}"
  for l in lines do logInfo m!"{l}"
