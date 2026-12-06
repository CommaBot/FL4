#!/usr/bin/env python3
"""Syntax-directed HOL to Lean 4 emitter for the generated reference.

The X64 mode indexes the raw Isabelle kernel export `aspec-full.jsonl`
and uses the checked-in Phase 1 symbol selection. The AArch64 mode uses
its Phase 1 indexes.
"""

from collections import defaultdict
from pathlib import Path
import json
import sys


LEAN_KEYWORDS = {
    "abbrev", "admit", "as", "at", "attribute", "axiom", "by", "calc", "catch", "class",
    "def", "deriving", "do", "elab", "elab_rules", "else", "end", "example", "exists",
    "export", "exposing", "extends", "finally", "for", "forall", "from", "fun", "have",
    "hiding", "if", "import", "in", "inductive", "infix", "infixl", "infixr", "init",
    "instance", "lemma", "let", "macro", "macro_rules", "match", "mut", "mutual",
    "namespace", "nomatch", "noncomputable", "notation", "of", "opaque", "open",
    "partial", "prefix", "private", "protected", "rec", "renaming", "return", "section",
    "set", "set_option", "show", "sorry", "structure", "syntax", "then", "theorem",
    "to", "try", "type", "universe", "unless", "unsafe", "using", "variable", "where",
    "with", "Type", "Prop", "Sort",
}

# Only these 6 non-list recursive Isabelle `function`-package functions emit
# their raw kernel `*_graph` / `*_rel` / `*_sumC` / `f` definitions directly
# (100% faithful to Isabelle's partial-function / lfp semantics without needing
# termination_by synthesis).
SIX_REC = [
    "ArchVSpaceAcc_A.AARCH64_A.pt_walk",
    "ArchVSpaceAcc_A.AARCH64_A.pt_lookup_from_level",
    "CSpace_A.resolve_address_bits'",
    "CSpace_A.rec_del",
    "CSpace_A.cap_revoke",
    "Deterministic_A.next_not_child",
]

# Known concrete length typedefs in ASpec (checked in Phase 1 type-comparisons)
HOL_TYPEDEF_LENS = {
    "Machine_A.X64_A.asid_high_len": 3,
    "Machine_A.X64_A.asid_len": 12,
    "Machine_A.X64_A.asid_low_len": 9,
    "Machine_A.X64_A.asid_rep_len": 64,
    "Platform.X64.irq_len": 8,
    "Platform.int_literal_len": 32,
    "Machine_Word_64_Basics.machine_word_len": 64,
    "Structs_B.ticks_len": 64,
    "Time.ticks_len": 64,
    "Platform.AARCH64.vs_index_len": 9,
    "Platform.AARCH64.irq_len": 9,
    "Platform.AARCH64.sgi_irq_len": 4,
    "Platform.AARCH64.sgi_target_len": 3,
    "Platform.AARCH64.pt_array_len": 512,
    "Platform.AARCH64.vs_array_len": 512,
    "Arch_Structs_A.AARCH64_A.ppn_len": 32,
    "Structures_A.domain_len": 8,
    "Structures_A.domain_duration_len": 56,
}

# Only 2 same-theory type+term collisions exist in ASpec:
TYPE_COLLISIONS = {
    "Arch_Structs_A.X64_A.aa_type": "aa_type_T",
    "Arch_Structs_A.AARCH64_A.aa_type": "aa_type_T",
    "Structures_A.a_type": "a_type_T",
}

# Isabelle `Enum.enum_class.enum` instances in ASpec
ENUM_INSTANCES = {
    "ArchInvocationLabels_H.AARCH64_H.arch_invocation_label":
        "ArchInvocationLabels_H.enum_arch_invocation_label_inst.enum_arch_invocation_label",
    "InvocationLabels_H.gen_invocation_labels":
        "InvocationLabels_H.enum_gen_invocation_labels_inst.enum_gen_invocation_labels",
    "InvocationLabels_H.invocation_label":
        "InvocationLabels_H.enum_invocation_label_inst.enum_invocation_label",
    "MachineTypes.AARCH64.register":
        "MachineTypes.enum_register_inst.enum_register",
    "MachineTypes.AARCH64.vcpureg":
        "MachineTypes.enum_vcpureg_inst.enum_vcpureg",
    "MachineTypes.AARCH64.vmpage_size":
        "MachineTypes.enum_vmpage_size_inst.enum_vmpage_size",
    "MachineTypes.AARCH64.vppievent_irq":
        "MachineTypes.enum_vppievent_irq_inst.enum_vppievent_irq",
}

STATE_EXT_METHODS = [
    "ext_init", "select_switch", "unwrap_ext", "wrap_ext", "wrap_ext_bool", "wrap_ext_op"
]


def esc(ident: str) -> str:
    ident = ident.replace("\\<mu>", "u")
    if ident in LEAN_KEYWORDS or (ident and ident[0].isdigit()):
        return f"«{ident}»"
    return ident


def short_thy(full_thy: str) -> str:
    return full_thy.split(".", 1)[-1]


def hol_numeral_type(ty):
    if not isinstance(ty, list) or not ty or ty[0] != "Type":
        return None
    nm, args = ty[1], ty[2]
    if nm == "Numeral_Type.num1" and not args:
        return 1
    if nm == "Numeral_Type.num0" and not args:
        return 0
    if nm in ("Numeral_Type.bit0", "Numeral_Type.bit1") and len(args) == 1:
        n = hol_numeral_type(args[0])
        if n is not None:
            return 2 * n + (1 if nm.endswith("bit1") else 0)
    if nm in HOL_TYPEDEF_LENS and not args:
        return HOL_TYPEDEF_LENS[nm]
    return None


def decode_hol_num(term):
    """Decode `Num.num.One`, `Num.num.Bit0`, `Num.num.Bit1` into a Python int."""
    if not isinstance(term, list) or not term:
        return None
    if term[0] == "Const" and term[1] == "Num.num.One":
        return 1
    if term[0] == "App" and term[1][0] == "Const":
        if term[1][1] == "Num.num.Bit0":
            n = decode_hol_num(term[2])
            return 2 * n if n is not None else None
        if term[1][1] == "Num.num.Bit1":
            n = decode_hol_num(term[2])
            return 2 * n + 1 if n is not None else None
    return None


def unapply(term):
    args = []
    cur = term
    while isinstance(cur, list) and cur and cur[0] == "App":
        args.append(cur[2])
        cur = cur[1]
    args.reverse()
    return cur, args


def fun_domains_and_ret(ty):
    doms = []
    cur = ty
    while isinstance(cur, list) and cur[:2] == ["Type", "fun"]:
        doms.append(cur[2][0])
        cur = cur[2][1]
    return doms, cur


def collect_tvars(ty, out):
    """Collect (name, sorts_tuple) in deterministic left-to-right order."""
    if not isinstance(ty, list) or not ty:
        return
    if ty[0] in ("TFree", "TVar"):
        nm = ty[1]
        sorts = tuple(ty[-1])
        if nm not in out:
            out[nm] = sorts
        else:
            # Merge sorts
            merged = list(out[nm])
            for s in sorts:
                if s not in merged:
                    merged.append(s)
            out[nm] = tuple(merged)
    elif ty[0] == "Type":
        for ch in ty[2]:
            collect_tvars(ch, out)
        if ty[1] == "Word.word" and ty[2][0][0] in ("TFree", "TVar"):
            width = ty[2][0][1]
            if "Type_Length.len" not in out[width]:
                out[width] += ("Type_Length.len",)


def unify_type_sorts(t_def, t_const, out):
    """Transfer sort constraints from constant's declared type `t_const` to TVars in `t_def`."""
    if not isinstance(t_def, list) or not t_def or not isinstance(t_const, list) or not t_const:
        return
    if t_def[0] in ("TFree", "TVar") and t_const[0] in ("TFree", "TVar"):
        nm = t_def[1]
        sorts = tuple(t_const[-1])
        merged = list(out.get(nm, ()))
        for s in sorts:
            if s not in merged:
                merged.append(s)
        out[nm] = tuple(merged)
    elif t_def[0] == "Type" and t_const[0] == "Type" and t_def[1] == t_const[1]:
        for a, b in zip(t_def[2], t_const[2]):
            unify_type_sorts(a, b, out)


def collect_term_tvars(term, out):
    if not isinstance(term, list) or not term:
        return
    tag = term[0]
    if tag == "Const":
        collect_tvars(term[2], out)
    elif tag == "App":
        collect_term_tvars(term[1], out)
        collect_term_tvars(term[2], out)
    elif tag == "Abs":
        collect_tvars(term[2], out)
        collect_term_tvars(term[3], out)
    elif tag in ("Free", "Var"):
        collect_tvars(term[-1], out)


def collect_term_consts(term, out):
    if not isinstance(term, list) or not term:
        return
    tag = term[0]
    if tag == "Const":
        out.add(term[1])
    elif tag == "App":
        collect_term_consts(term[1], out)
        collect_term_consts(term[2], out)
    elif tag == "Abs":
        collect_term_consts(term[3], out)


def clean_tvar(name: str) -> str:
    s = name.lstrip("'").replace(".", "_")
    return f"tv_{s}"


def clean_var(name: str, used=None) -> str:
    s = name.replace("'", "_p").replace("\\<mu>", "u").replace(".", "_")
    if not s or not (s[0].isalpha() or s[0] == "_"):
        s = "v_" + s
    if s in LEAN_KEYWORDS:
        s = "v_" + s
    if used is not None:
        base = s
        k = 1
        while s in used:
            s = f"{base}_{k}"
            k += 1
        used.add(s)
    return s


def index_x64_export(raw):
    """Recover the used declaration and theory indexes from the same export."""
    tools = Path(__file__).resolve().parent
    theories = set((tools / "phase1-theories.txt").read_text().splitlines())
    by_theory = {}
    parents = {}

    def symbol(theory, name):
        return by_theory.setdefault((theory, name), {"theory": theory, "entries": []})

    while line := raw.readline():
        offset = raw.tell() - len(line)
        row = json.loads(line)
        theory = row.get("theory")
        if theory not in theories:
            continue
        kind = row["kind"]
        if kind == "inventory":
            parents[theory] = row["parents"]
            for name, classification in row["symbol_classes"].items():
                symbol(theory, name)["classification"] = classification
        elif kind in ("type", "constant", "record", "constructors"):
            entry = row["entry"]
            declaration = symbol(theory, entry["name"])
            declaration["entries"].append((kind, offset))
            if kind == "constant":
                declaration["classification"] = entry["classification"]
        elif kind == "definition":
            symbol(theory, row["constant"])["entries"].append((kind, offset))
        elif kind == "spec_rule":
            for name in row["heads"]:
                symbol(theory, name)["entries"].append((kind, offset))
        elif kind in ("class", "locale"):
            symbol(theory, row["name"])["entries"].append((kind, offset))

    missing_theories = theories - parents.keys()
    if missing_theories:
        raise ValueError(f"Missing X64 export theories: {sorted(missing_theories)}")
    # The audited Phase 1 index orders rows by theory and name before
    # collapsing duplicate names. Preserve that selection here.
    return {name: by_theory[theory, name] for theory, name in sorted(by_theory)}, parents


class Emitter:
    def __init__(self, evidence_dir: Path, out_dir: Path, arch: str = "AARCH64"):
        self.ev = evidence_dir
        self.out = out_dir
        self.is_x64 = arch == "X64"
        self.lean_namespace = "L4vRefX64" if self.is_x64 else "L4vRefA64"
        self.machine_state_rest = f"MachineTypes.{arch}.machine_state_rest"
        self.enums = dict(ENUM_INSTANCES)
        self.recursive_functions = list(SIX_REC)
        if self.is_x64:
            self.enums = {
                name.replace(".AARCH64_H.", ".X64_H.").replace(".AARCH64.", ".X64."): value
                for name, value in self.enums.items()
                if not name.endswith((".vcpureg", ".vppievent_irq"))
            }
            # GDT selectors use the generated enumeration in RegisterSet/X64.lhs.
            self.enums["MachineTypes.X64.gdtslot"] = "MachineTypes.enum_gdtslot_inst.enum_gdtslot"
            self.recursive_functions = [n for n in SIX_REC if not n.startswith("ArchVSpaceAcc_A.")]
        self.raw = (self.ev / "aspec-full.jsonl").open("rb")

        if self.is_x64:
            self.hol_decls, self.thy_parents = index_x64_export(self.raw)
            selection = Path(__file__).resolve().with_name("phase1-symbols.txt")
            self.authored_names = set(selection.read_text().splitlines())
            self.authored_names.update((self.machine_state_rest, "Arch_Structs_A.X64_A.iotable_size"))
            missing_symbols = self.authored_names - self.hol_decls.keys()
            if missing_symbols:
                raise ValueError(f"Missing X64 export symbols: {sorted(missing_symbols)}")
        else:
            with (self.ev / "hol-declarations.jsonl").open() as index:
                self.hol_decls = {row["name"]: row for line in index if (row := json.loads(line))}
            with (self.ev / "phase1-coverage.jsonl").open() as coverage:
                self.authored_names = {row["name"] for line in coverage
                                       if (row := json.loads(line))["side"] == "hol" and row["authored"]}
            self.thy_parents = {}
            for line in self.raw:
                if b'"kind":"inventory"' in line:
                    record = json.loads(line)
                    self.thy_parents[record["theory"]] = record["parents"]
        # Add helper defs for SIX_REC, ENUM_INSTANCES, and state_ext instances
        self.extra_defs = set()
        for v in self.enums.values():
            if v in self.hol_decls:
                self.extra_defs.add(v)
        for b in self.recursive_functions:
            for suf in ("_graph", "_rel", "_sumC"):
                if b + suf in self.hol_decls:
                    self.extra_defs.add(b + suf)
        for nm in self.hol_decls:
            if nm.startswith("Deterministic_A.state_ext_unit_inst.") or nm.startswith("Deterministic_A.state_ext_det_ext_ext_inst."):
                if any(e[0] == "definition" for e in self.hol_decls[nm]["entries"]):
                    self.extra_defs.add(nm)
        # Also add the few internal helpers referenced by authored bodies (not in authored_names)
        for nm in [
            "Structures_A.cap.is_ArchObjectCap",
            f"MachineOps.{arch}.user_context.user_fpu_state",
            f"MachineOps.{arch}.user_context.user_regs",
            "Structures_A.message_info.mi_length",
            "Structures_A.message_info.mi_extra_caps",
            "Structures_A.message_info.mi_caps_unwrapped",
            "Structures_A.message_info.mi_label",
            "Deterministic_A.state_ext_class.unwrap_ext",
            "Deterministic_A.state_ext_class.wrap_ext",
        ]:
            if nm in self.hol_decls:
                self.extra_defs.add(nm)

        self.emit_names = self.authored_names | self.extra_defs

        # Map every emitted symbol to its Lean qualified name & theory
        self.datatypes = {}       # hol_type_name -> (theory, lean_qname, tparams, [(ctor_hol, ctor_short, arg_types)])
        self.ctor_to_dt = {}      # ctor_hol_name -> (dt_hol_name, lean_ctor_qname)
        self.records = {}         # hol_rec_name -> (theory, lean_ext_qname, parent_hol, tparams, [(fld_hol, fld_short, fld_ty)])
        self.rec_ext_types = {}   # e.g. "Structures_A.tcb.tcb_ext" -> hol_rec_name
        self.const_qname = {}     # hol_const_name -> lean_qname
        self.type_qname = {}      # hol_type_name -> lean_qname
        self.const_types = {}     # hol_const_name -> hol_type
        self.sym_theory = {}      # hol_name -> theory
        self.record_fields_map = {}  # hol_field_name -> (hol_rec_name, fld_short, is_child)
        self.rec_derived_consts = set()  # record accessors/updaters/make/extend/truncate/fields/more

        self._index_all()

    def read_at(self, loc):
        off = loc[1] if isinstance(loc, list) else loc
        self.raw.seek(off)
        return json.loads(self.raw.readline())

    def _index_all(self):
        # 1. Index datatypes, records, typedecls, constants
        for nm in sorted(self.emit_names):
            r = self.hol_decls[nm]
            thy = r["theory"]
            sthy = short_thy(thy)
            self.sym_theory[nm] = thy
            entries = r["entries"]
            eks = {e[0] for e in entries}

            # Record
            for e in entries:
                if e[0] == "record":
                    rec = self.read_at(e[1])["entry"]
                    short = nm.rsplit(".", 1)[-1]
                    ext_hol = f"{nm}.{short}_ext"
                    ext_lean = f"L4vRefA64.Spec.{sthy}.{esc(short + '_ext')}"
                    self.rec_ext_types[ext_hol] = nm
                    self.type_qname[ext_hol] = ext_lean
                    self.type_qname[nm] = f"L4vRefA64.Spec.{sthy}.{esc(short)}"
                    parent = rec.get("parent")
                    parent_hol = parent[0] if parent else None
                    # Determine type params of record (only Structures_A.state has 'z)
                    tparams = []
                    for _, fty in rec.get("fields", []):
                        tvs = {}
                        collect_tvars(fty, tvs)
                        for tv in tvs:
                            if tv not in tparams:
                                tparams.append(tv)
                    fields = []
                    for fnm, fty in rec.get("fields", []):
                        fshort = fnm.rsplit(".", 1)[-1]
                        fields.append((fnm, fshort, fty))
                        self.record_fields_map[fnm] = (nm, fshort, parent_hol is not None)
                        self.rec_derived_consts.add(fnm)
                        self.rec_derived_consts.add(fnm + "_update")
                        if parent_hol is not None:
                            self.const_qname[fnm] = f"L4vRefA64.Spec.{sthy}.{esc(short)}.{esc(fshort)}"
                        else:
                            self.const_qname[fnm] = f"L4vRefA64.Spec.{sthy}.{esc(short + '_ext')}.{esc(fshort)}"
                        self.const_qname[fnm + "_update"] = f"L4vRefA64.Spec.{sthy}.{esc(short)}.{esc(fshort + '_update')}"
                    self.records[nm] = (thy, ext_lean, parent_hol, tparams, fields)
                    self.const_qname[ext_hol] = f"{ext_lean}.mk"
                    for suf in ("truncate", "extend", "fields", "more", "more_update", "make"):
                        self.rec_derived_consts.add(f"{nm}.{suf}")
                    self.rec_derived_consts.add(ext_hol)
                    if parent_hol is None:
                        self.const_qname[f"{nm}.truncate"] = f"L4vRefA64.Spec.{sthy}.{esc(short)}.truncate"
                        self.const_qname[f"{nm}.extend"] = f"L4vRefA64.Spec.{sthy}.{esc(short)}.extend"
                    else:
                        self.const_qname[f"{nm}.fields"] = f"L4vRefA64.Spec.{sthy}.{esc(short)}.fields"

            # Datatype
            for e in entries:
                if e[0] == "constructors":
                    rec = self.read_at(e[1])["entry"]
                    short = TYPE_COLLISIONS.get(nm, nm.rsplit(".", 1)[-1])
                    dt_lean = f"L4vRefA64.Spec.{sthy}.{esc(short)}"
                    self.type_qname[nm] = dt_lean
                    ctors = []
                    tparams = []
                    for c in rec.get("constructors", []):
                        if isinstance(c, list) and len(c) == 3 and c[0] == "Const":
                            cnm, cty = c[1], c[2]
                        else:
                            cnm, cty = c[0], c[1]
                        cshort = cnm.rsplit(".", 1)[-1]
                        if self.is_x64 and cshort == short:
                            cshort = "mk"
                        doms, ret = fun_domains_and_ret(cty)
                        tvs = {}
                        collect_tvars(ret, tvs)
                        for tv in tvs:
                            if tv not in tparams:
                                tparams.append(tv)
                        cq = f"{dt_lean}.{esc(cshort)}"
                        ctors.append((cnm, cshort, doms, cty))
                        self.ctor_to_dt[cnm] = (nm, cq)
                        self.const_qname[cnm] = cq
                        self.const_types[cnm] = cty
                    self.datatypes[nm] = (thy, dt_lean, tparams, ctors)
                    dt_base = nm.rsplit(".", 1)[-1]
                    self.const_qname[f"{nm}.case_{dt_base}"] = f"L4vRefA64.Spec.{sthy}.{esc('case_' + dt_base)}"

            # typedecl: machine_state_rest
            if nm == self.machine_state_rest:
                self.type_qname[nm] = f"L4vRefA64.Spec.{sthy}.machine_state_rest"

            # Constant declaration
            for e in entries:
                if e[0] == "constant":
                    rec = self.read_at(e[1])["entry"]
                    cty = rec.get("type")
                    self.const_types[nm] = cty
                    if nm not in self.const_qname:
                        short = nm.rsplit(".", 1)[-1]
                        # Special disambiguation for enum instances / datatype selectors
                        if nm.startswith("Deterministic_A.state_ext_class."):
                            self.const_qname[nm] = f"L4vRefA64.Spec.Deterministic_A.state_ext_class.{esc(short)}"
                        elif nm.startswith("Deterministic_A.state_ext_unit_inst.") or nm.startswith("Deterministic_A.state_ext_det_ext_ext_inst."):
                            self.const_qname[nm] = f"L4vRefA64.Spec.Deterministic_A.{esc(short)}"
                        elif nm.rsplit(".", 1)[0] in self.datatypes and nm not in self.ctor_to_dt:
                            pdt = nm.rsplit(".", 1)[0]
                            pdt_short = TYPE_COLLISIONS.get(pdt, pdt.rsplit(".", 1)[-1])
                            self.const_qname[nm] = f"L4vRefA64.Spec.{sthy}.{esc(pdt_short)}.{esc(short)}"
                        else:
                            self.const_qname[nm] = f"L4vRefA64.Spec.{sthy}.{esc(short)}"

    def emit_type(self, ty, tvar_map=None) -> str:
        if tvar_map is None:
            tvar_map = {}
        if not isinstance(ty, list) or not ty:
            return "Unit"
        tag = ty[0]
        if tag in ("TFree", "TVar"):
            nm = ty[1]
            if nm in tvar_map:
                return tvar_map[nm]
            return clean_tvar(nm)
        if tag != "Type":
            raise ValueError(f"Unknown type tag: {ty}")
        nm, args = ty[1], ty[2]

        # Word.word L
        if nm == "Word.word" and len(args) == 1:
            n = hol_numeral_type(args[0])
            if n is not None:
                return f"(BitVec {n})"
            if args[0][0] in ("TFree", "TVar"):
                wvar = tvar_map.get(args[0][1], "w_" + clean_tvar(args[0][1]))
                return f"(BitVec {wvar})"
            raise ValueError(f"Unsupported word length type: {args[0]}")

        # Standalone numeral type (vm_level = 5)
        n = hol_numeral_type(ty)
        if n is not None:
            return f"(Fin {n})"

        if nm == "HOL.bool":
            return "Bool"
        if nm == "Nat.nat":
            return "Nat"
        if nm == "Int.int":
            return "Int"
        if nm == "Product_Type.unit":
            return "Unit"
        if nm == "Product_Type.prod":
            return f"({self.emit_type(args[0], tvar_map)} × {self.emit_type(args[1], tvar_map)})"
        if nm == "Sum_Type.sum":
            return f"(Sum {self.emit_type(args[0], tvar_map)} {self.emit_type(args[1], tvar_map)})"
        if nm == "List.list":
            return f"(List {self.emit_type(args[0], tvar_map)})"
        if nm == "Option.option":
            return f"(Option {self.emit_type(args[0], tvar_map)})"
        if nm == "Set.set":
            return f"(Set {self.emit_type(args[0], tvar_map)})"
        if nm == "fun":
            return f"({self.emit_type(args[0], tvar_map)} → {self.emit_type(args[1], tvar_map)})"
        if nm == "itself":
            return f"(HolItself {self.emit_type(args[0], tvar_map)})"
        if nm == "prop":
            return "Prop"

        if nm in self.type_qname:
            q = self.type_qname[nm]
            if not args:
                return q
            a_str = " ".join(self.emit_type(a, tvar_map) for a in args)
            return f"({q} {a_str})"

        raise ValueError(f"Unmapped HOL type: {ty}")

    def build_tvar_binders(self, tvars_dict):
        """Given {hol_tvar: sorts_tuple}, return (binder_str, tvar_map, w_tvar_names)."""
        binders = []
        tvar_map = {}
        w_tvars = set()
        for tv, sorts in tvars_dict.items():
            if "Type_Length.len" in sorts:
                wname = "w_" + clean_tvar(tv)
                tvar_map[tv] = wname
                w_tvars.add(tv)
                binders.append(f"{{{wname} : Nat}}")
            else:
                lname = clean_tvar(tv)
                tvar_map[tv] = lname
                binders.append(f"{{{lname} : Type}}")
                # Every HOL type is nonempty
                binders.append(f"[Nonempty {lname}]")
                if "Deterministic_A.state_ext" in sorts:
                    binders.append(f"[L4vRefA64.Spec.Deterministic_A.state_ext_class {lname}]")
                if "Num.numeral" in sorts:
                    binders.append(f"[HolNumeral {lname}]")
                if "Groups.zero" in sorts:
                    binders.append(f"[HolZero {lname}]")
                if "Orderings.ord" in sorts:
                    binders.append(f"[HolOrd {lname}]")
                if self.is_x64 and "Bit_Operations.semiring_bit_operations" in sorts:
                    binders.append(f"[HolShiftMask {lname}]")
        return " ".join(binders), tvar_map, w_tvars

    def emit_const_app(self, nm, cty, args, env, tvar_map):
        """Emit application of HOL constant `nm` (with instantiated type `cty`) to `args`."""
        def E(t):
            return self.emit_term(t, env, tvar_map)

        def T(ty):
            return self.emit_type(ty, tvar_map)

        # ---- Special syntax / numerals ----
        if nm == "Num.numeral_class.numeral" and len(args) == 1:
            val = decode_hol_num(args[0])
            if val is not None:
                _, ret = fun_domains_and_ret(cty)
                return f"(HolNumeral.ofNatVal (α := {T(ret)}) {val})"
        if nm == "Groups.zero_class.zero" and not args:
            return f"(HolZero.zeroVal (α := {T(cty)}))"
        if nm == "Groups.one_class.one" and not args:
            return f"(HolOne.oneVal (α := {T(cty)}))"
        if nm == "Type_Length.len0_class.len_of" and len(args) == 1:
            doms, _ = fun_domains_and_ret(cty)
            # doms[0] is ["Type", "itself", [L]]
            L = doms[0][2][0]
            n = hol_numeral_type(L)
            if n is not None:
                return f"({n} : Nat)"
            if L[0] in ("TFree", "TVar"):
                return tvar_map.get(L[1], "w_" + clean_tvar(L[1]))
            raise ValueError(f"Unsupported len_of type: {L}")
        if nm == "Pure.type" and not args:
            # cty is itself A
            A = cty[2][0]
            if A[0] in ("TFree", "TVar") and A[1] in tvar_map and tvar_map[A[1]].startswith("w_"):
                return f"(HolItself.type (α := BitVec {tvar_map[A[1]]}))"
            return f"(HolItself.type (α := {T(A)}))"

        # ---- Core HOL logic ----
        if nm in ("HOL.True", "HOL.induct_true") and not args:
            return "true"
        if nm == "HOL.False" and not args:
            return "false"
        if nm == "Product_Type.Unity" and not args:
            return "()"
        if nm == "HOL.undefined" and not args:
            return f"(holUndefined (α := {T(cty)}))"
        if nm == "HOL.Not":
            return self._apply("holNot", args, env, tvar_map)
        if nm in ("HOL.conj", "HOL.induct_conj"):
            return self._apply("holConj", args, env, tvar_map)
        if nm == "HOL.disj":
            return self._apply("holDisj", args, env, tvar_map)
        if nm in ("HOL.implies", "HOL.induct_implies"):
            return self._apply("holImp", args, env, tvar_map)
        if nm in ("HOL.eq", "HOL.induct_equal"):
            return self._apply("holEq", args, env, tvar_map)
        if nm == "HOL.not_equal":
            return self._apply("holNotEq", args, env, tvar_map)
        if nm in ("HOL.All", "HOL.induct_forall"):
            return self._apply("holAll", args, env, tvar_map)
        if nm == "HOL.Ex":
            return self._apply("holEx", args, env, tvar_map)
        if nm == "HOL.Ex1":
            return self._apply("holEx1", args, env, tvar_map)
        if nm == "HOL.If":
            return self._apply("holIf", args, env, tvar_map)
        if nm == "HOL.Let":
            return self._apply("holLet", args, env, tvar_map)
        if nm == "HOL.The":
            return self._apply("holThe", args, env, tvar_map)
        if nm == "Fun_Def.THE_default":
            return self._apply("holTheDefault", args, env, tvar_map)
        if nm == "Hilbert_Choice.Eps":
            return self._apply("holEps", args, env, tvar_map)
        if nm == "Wellfounded.accp":
            return self._apply("holAccp", args, env, tvar_map)
        if nm == "Inductive.complete_lattice_class.lfp":
            # Dispatch holLfp1 vs holLfp2 by type
            doms, ret = fun_domains_and_ret(cty)
            rdoms, rret = fun_domains_and_ret(ret)
            if len(rdoms) == 2 and rret == ["Type", "HOL.bool", []]:
                return self._apply("holLfp2", args, env, tvar_map)
            if len(rdoms) == 1 and rret == ["Type", "HOL.bool", []]:
                return self._apply("holLfp1", args, env, tvar_map)
            return self._apply("HolCompleteLattice.holLfp", args, env, tvar_map)

        # ---- Arithmetic / Orders / Lattices ----
        if nm == "Groups.plus_class.plus":
            return self._apply("HolAdd.addVal", args, env, tvar_map)
        if nm == "Groups.minus_class.minus":
            return self._apply("HolSub.subVal", args, env, tvar_map)
        if nm == "Groups.times_class.times":
            return self._apply("HolMul.mulVal", args, env, tvar_map)
        if nm == "Rings.divide_class.divide":
            return self._apply("HolDiv.divVal", args, env, tvar_map)
        if nm == "Groups.uminus_class.uminus":
            return self._apply("HolNeg.negVal", args, env, tvar_map)
        if nm == "Power.power_class.power":
            return self._apply("HolPow.powVal", args, env, tvar_map)
        if nm == "Orderings.ord_class.less":
            return self._apply("holLt", args, env, tvar_map)
        if nm == "Orderings.ord_class.greater":
            return self._apply("(fun a b => holLt b a)", args, env, tvar_map)
        if nm == "Orderings.ord_class.less_eq":
            return self._apply("holLe", args, env, tvar_map)
        if nm == "Orderings.ord_class.min":
            return self._apply("holMin", args, env, tvar_map)
        if nm == "Orderings.ord_class.Least":
            return self._apply("holLeast", args, env, tvar_map)
        if nm == "Lattices_Big.linorder_class.Max":
            return self._apply("holMax", args, env, tvar_map)
        if nm == "Orderings.bot_class.bot":
            return f"(HolCompleteLattice.holBot (α := {T(cty)}))"
        if nm == "Orderings.top_class.top":
            return f"(HolCompleteLattice.holTop (α := {T(cty)}))"
        if nm == "Lattices.inf_class.inf":
            return self._apply("HolCompleteLattice.holInf", args, env, tvar_map)
        if nm == "Lattices.sup_class.sup":
            return self._apply("HolCompleteLattice.holSup", args, env, tvar_map)
        if nm == "Rings.dvd_class.dvd":
            return self._apply("holDvd", args, env, tvar_map)
        if nm == "Nat.Suc":
            return self._apply("Nat.succ", args, env, tvar_map)
        if nm == "Nat.semiring_1_class.of_nat":
            _, ret = fun_domains_and_ret(cty)
            return self._apply(f"(holOfNat (α := {T(ret)}))", args, env, tvar_map)
        if nm == "Int.ring_1_class.of_int":
            _, ret = fun_domains_and_ret(cty)
            if ret[:2] == ["Type", "Word.word"]:
                w = hol_numeral_type(ret[2][0])
                return self._apply(f"(holOfInt (w := {w}))", args, env, tvar_map)
            return self._apply("holId", args, env, tvar_map)
        if nm == "Int.nat":
            return self._apply("holIntToNat", args, env, tvar_map)
        if nm == "Nat.size_class.size":
            return self._apply("holSize", args, env, tvar_map)

        # ---- Bit operations / Word_Lib ----
        if nm in ("Bit_Operations.semiring_bit_operations_class.and", "Word_Syntax.wordAND"):
            return self._apply("holWordAnd", args, env, tvar_map)
        if nm == "Bit_Operations.semiring_bit_operations_class.or":
            return self._apply("holWordOr", args, env, tvar_map)
        if nm in ("Bit_Operations.ring_bit_operations_class.not", "Word_Syntax.wordNOT"):
            return self._apply("holWordNot", args, env, tvar_map)
        if nm == "Bit_Shifts_Infix_Syntax.semiring_bit_operations_class.shiftl":
            if self.is_x64:
                _, ret = fun_domains_and_ret(cty)
                if ret[0] in ("TFree", "TVar"):
                    return self._apply("HolShiftMask.shiftLeft", args, env, tvar_map)
            return self._apply("holWordShiftl", args, env, tvar_map)
        if nm == "Bit_Shifts_Infix_Syntax.semiring_bit_operations_class.shiftr":
            return self._apply("holWordShiftr", args, env, tvar_map)
        if nm == "Bit_Operations.semiring_bit_operations_class.mask":
            _, ret = fun_domains_and_ret(cty)
            if self.is_x64 and ret[0] in ("TFree", "TVar"):
                return self._apply(f"(HolShiftMask.mask (α := {T(ret)}))", args, env, tvar_map)
            w = self._word_w(ret, tvar_map)
            return self._apply(f"(holWordMask (w := {w}))", args, env, tvar_map)
        if nm == "Bit_Operations.semiring_bits_class.bit":
            return self._apply("holWordBit", args, env, tvar_map)
        if nm == "Bit_Operations.semiring_bit_operations_class.take_bit":
            return self._apply("holWordTakeBit", args, env, tvar_map)
        if nm == "HaskellLib_H.bit":
            _, ret = fun_domains_and_ret(cty)
            w = self._word_w(ret, tvar_map)
            return self._apply(f"(holHaskellBit (w := {w}))", args, env, tvar_map)
        if nm == "Word.semiring_1_class.unsigned":
            _, ret = fun_domains_and_ret(cty)
            if ret == ["Type", "Nat.nat", []]:
                return self._apply("holUnsigned", args, env, tvar_map)
            if ret[:2] == ["Type", "Word.word"]:
                w = self._word_w(ret, tvar_map)
                return self._apply(f"(holUcast (w := {w}))", args, env, tvar_map)
            if ret == ["Type", "Int.int", []]:
                return self._apply("(fun x => Int.ofNat (holUnsigned x))", args, env, tvar_map)
            return self._apply(f"(fun x => holOfNat (α := {T(ret)}) (holUnsigned x))", args, env, tvar_map)
        if nm == "HaskellLib_H.fromIntegral":
            doms, ret = fun_domains_and_ret(cty)
            if doms[0][:2] == ["Type", "Word.word"] and ret[:2] == ["Type", "Word.word"]:
                w = self._word_w(ret, tvar_map)
                return self._apply(f"(holUcast (w := {w}))", args, env, tvar_map)
            if doms[0] == ["Type", "Nat.nat", []]:
                return self._apply(f"(holOfNat (α := {T(ret)}))", args, env, tvar_map)
            return self._apply(f"(fun x => holOfNat (α := {T(ret)}) (holUnsigned x))", args, env, tvar_map)
        if nm == "Legacy_Aliases.max_word":
            w = self._word_w(cty, tvar_map)
            return f"(holMaxWord (w := {w}))"
        if nm == "Reversed_Bit_Lists.to_bl":
            return self._apply("holToBl", args, env, tvar_map)
        if nm == "Reversed_Bit_Lists.of_bl":
            _, ret = fun_domains_and_ret(cty)
            w = self._word_w(ret, tvar_map)
            return self._apply(f"(holOfBl (w := {w}))", args, env, tvar_map)
        if nm == "Word.word_rcat":
            _, ret = fun_domains_and_ret(cty)
            n = self._word_w(ret, tvar_map)
            return self._apply(f"(holWordRcat (n := {n}))", args, env, tvar_map)
        if nm == "Rsplit.word_rsplit":
            _, ret = fun_domains_and_ret(cty)
            # ret is List (BitVec m)
            m = self._word_w(ret[2][0], tvar_map)
            return self._apply(f"(holWordRsplit (m := {m}))", args, env, tvar_map)
        if nm == "Word.rep":
            return self._apply("holWordRep", args, env, tvar_map)

        # ---- Direct primitive map ----
        DIRECT = {
            "Fun.id": "holId",
            "Fun.comp": "holComp",
            "Fun.fun_upd": "holFunUpd",
            "Fun.map_fun": "holMapFun",
            "Monad_Lib.K": "holK",
            "Lib.const": "holK",
            "Monad_Lib.fun_app": "holFunApp",
            "Monad_Lib.swp": "holSwp",
            "Product_Type.Pair": "Prod.mk",
            "Product_Type.prod.fst": "Prod.fst",
            "Product_Type.prod.snd": "Prod.snd",
            "Product_Type.prod.case_prod": "holCaseProd",
            "Product_Type.bool.case_bool": "holCaseBool",
            "Option.option.None": "Option.none",
            "Option.option.Some": "Option.some",
            "Option.option.case_option": "holCaseOption",
            "Option.option.the": "holTheOpt",
            "Option.option.map_option": "holMapOption",
            "Option.option.set_option": "holSetOption",
            "Sum_Type.Inl": "Sum.inl",
            "Sum_Type.Inr": "Sum.inr",
            "Sum_Type.sum.case_sum": "holCaseSum",
            "Sum_Type.sum.isl": "holIsl",
            "Sum_Type.sum.projl": "holProjl",
            "Sum_Type.sum.projr": "holProjr",
            "Set.Collect": "holCollect",
            "Set.Bex": "holBex",
            "Set.member": "holMember",
            "Set.insert": "holInsert",
            "Set.image": "holImage",
            "Set.empty": "(∅ : Set _)",
            "Set_Interval.ord_class.atLeastAtMost": "holAtLeastAtMost",
            "Set_Interval.ord_class.atLeastLessThan": "holAtLeastLessThan",
            "Map.dom": "holDom",
            "Map.ran": "holRan",
            "Transitive_Closure.trancl": "holTrancl",
            "Transitive_Closure.rtrancl": "holRtrancl",
            "List.list.Nil": "List.nil",
            "List.list.Cons": "List.cons",
            "List.list.case_list": "holCaseList",
            "List.list.hd": "holHd",
            "List.list.tl": "holTl",
            "List.last": "holLast",
            "List.butlast": "holButlast",
            "List.nth": "holNth",
            "List.list.set": "holListSet",
            "List.length": "List.length",
            "List.list.map": "holListMap",
            "List.append": "holListAppend",
            "List.take": "holListTake",
            "List.drop": "holListDrop",
            "List.filter": "holListFilter",
            "List.takeWhile": "holListTakeWhile",
            "List.dropWhile": "holListDropWhile",
            "List.find": "holListFind",
            "List.replicate": "holListReplicate",
            "List.rev": "holListRev",
            "List.zip": "holListZip",
            "List.removeAll": "holListRemoveAll",
            "List.list_update": "holListUpdate",
            "List.fold": "holListFold",
            "List.foldr": "holListFoldr",
            "List.upt": "holListUpt",
            "List.upto": "holListUpto",
            "List.distinct": "holListDistinct",
            "Groups_List.monoid_add_class.sum_list": "holSumList",
            "Enumeration.the_index": "holTheIndex",
            "Enumeration.enum_class.fromEnum": "holFromEnum",
            "HaskellLib_H.HS_bit_class.shiftL": "holWordShiftl",
            "HaskellLib_H.HS_bit_class.shiftR": "holWordShiftr",
            "HaskellLib_H.infix_apply": "(fun a f b => f a b)",
            "HaskellLib_H.forM_x": "(fun xs f => holMapMx f xs)",
            "Enumeration.enum_class.toEnum": "holToEnum",
            "Enumeration.upto_enum": "holUptoEnum",
            "Enumeration_Word.upto_enum_step": "holUptoEnumStep",
            "Enumeration.enum_class.assocs": "holAssocs",
            "Nondet_Monad.return": "holReturn",
            "Nondet_Monad.bind": "holBind",
            "Nondet_Monad.K_bind": "holKBind",
            "Nondet_Monad.get": "holGet",
            "Nondet_Monad.put": "holPut",
            "Nondet_Monad.gets": "holGets",
            "Nondet_Monad.modify": "holModify",
            "Nondet_Monad.select": "holSelect",
            "Nondet_Monad.select_f": "holSelectF",
            "Nondet_Empty_Fail.mk_ef": "holMkEf",
            "Nondet_Monad.fail": "holFail",
            "Nondet_Monad.assert": "holAssert",
            "Nondet_Monad.state_assert": "holStateAssert",
            "Nondet_Monad.assert_opt": "holAssertOpt",
            "Nondet_Monad.gets_the": "holGetsThe",
            "Nondet_Monad.gets_map": "holGetsMap",
            "Nondet_Monad.when": "holWhen",
            "Nondet_Monad.unless": "holUnless",
            "Nondet_Monad.liftM": "holLiftM",
            "Nondet_Monad.maybeM": "holMaybeM",
            "Nondet_Monad.mapM": "holMapM",
            "Nondet_Monad.mapM_x": "holMapMx",
            "Nondet_Monad.zipWithM": "holZipWithM",
            "Nondet_Monad.zipWithM_x": "holZipWithMx",
            "Nondet_Monad.whileLoop": "holWhileLoop",
            "Nondet_Monad.returnOk": "holReturnOk",
            "Nondet_Monad.throwError": "holThrowError",
            "Nondet_Monad.liftE": "holLiftE",
            "Nondet_Monad.bindE": "holBindE",
            "Nondet_Monad.whenE": "holWhenE",
            "Nondet_Monad.unlessE": "holUnlessE",
            "Nondet_Monad.assertE": "holAssertE",
            "Nondet_Monad.throw_opt": "holThrowOpt",
            "Nondet_Monad.catch": "holCatch",
            "Nondet_Monad.handleE'": "holHandleE'",
            "Nondet_Monad.handleE": "holHandleE",
            "Nondet_Monad.liftME": "holLiftME",
            "Nondet_Monad.mapME": "holMapME",
            "Nondet_Monad.mapME_x": "holMapMEx",
            "Reader_Option_Monad.oreturn": "holOReturn",
            "Reader_Option_Monad.ofail": "holOFail",
            "Reader_Option_Monad.obind": "holOBind",
            "Reader_Option_Monad.oassert": "holOAssert",
            "Reader_Option_Monad.oassert_opt": "holOAssertOpt",
            "Reader_Option_Monad.oliftM": "holOLiftM",
            "Reader_Option_Monad.asks": "holAsks",
            "Reader_Option_Monad.opt_map": "holOptMap",
            "Reader_Option_Monad.opt_map_Some": "holOptMapSome",
            "Reader_Option_Monad.opt_pred": "holOptPred",
        }
        if nm == "Enum.enum_class.enum":
            # cty is List T
            elem_ty = cty[2][0]
            if elem_ty[0] == "Type" and elem_ty[1] in self.enums:
                return self.const_qname[self.enums[elem_ty[1]]]
            return f"(HolEnum.enumList (α := {T(elem_ty)}))"
        if nm == "Enumeration.enum_class.minBound":
            return f"(holMinBound (α := {T(cty)}))"
        if nm == "Enumeration.enum_class.maxBound":
            return f"(holMaxBound (α := {T(cty)}))"
        if nm == "Option.option.None" and not args:
            elem_ty = cty[2][0]
            return f"(Option.none (α := {T(elem_ty)}))"
        if nm == "List.list.Nil" and not args:
            elem_ty = cty[2][0]
            return f"(List.nil (α := {T(elem_ty)}))"
        if nm == "Nondet_Monad.fail" and not args:
            return f"(holFail : {T(cty)})"
        if nm == "Reader_Option_Monad.ofail" and not args:
            return f"(holOFail : {T(cty)})"
        if nm == "Nondet_Monad.get" and not args:
            return f"(holGet : {T(cty)})"
        if nm == "Set.empty" and not args:
            elem_ty = cty[2][0]
            return f"(∅ : Set {T(elem_ty)})"
        if nm == "Sum_Type.sum.Inl":
            # cty = fun [A, Sum [A, B]]
            sum_ty = cty[2][1]
            return self._apply(f"(@Sum.inl {T(sum_ty[2][0])} {T(sum_ty[2][1])})", args, env, tvar_map)
        if nm == "Sum_Type.sum.Inr":
            # cty = fun [B, Sum [A, B]]
            sum_ty = cty[2][1]
            return self._apply(f"(@Sum.inr {T(sum_ty[2][0])} {T(sum_ty[2][1])})", args, env, tvar_map)
        if nm in ("Nondet_Monad.returnOk", "Nondet_Monad.throwError", "Nondet_Monad.liftE",
                  "Nondet_Monad.assertE", "Nondet_Monad.throw_opt"):
            # Extract (σ, E, A) from the Nondet_Monad return type σ → Set ((Sum E A) × σ) × Bool
            _, ret_m = fun_domains_and_ret(cty)
            # ret_m is prod [set [prod [Sum [E, A], σ]], bool]
            try:
                inner_prod = ret_m[2][0][2][0]  # prod [Sum [E, A], σ]
                sum_ty = inner_prod[2][0]       # Sum [E, A]
                E_ty, A_ty = sum_ty[2][0], sum_ty[2][1]
                if nm == "Nondet_Monad.returnOk":
                    return self._apply(f"(holReturnOk (ε := {T(E_ty)}))", args, env, tvar_map)
                if nm == "Nondet_Monad.throwError":
                    return self._apply(f"(holThrowError (α := {T(A_ty)}))", args, env, tvar_map)
                if nm == "Nondet_Monad.liftE":
                    return self._apply(f"(holLiftE (ε := {T(E_ty)}))", args, env, tvar_map)
                if nm == "Nondet_Monad.assertE":
                    return self._apply(f"(holAssertE (ε := {T(E_ty)}))", args, env, tvar_map)
                if nm == "Nondet_Monad.throw_opt":
                    return self._apply(f"(holThrowOpt (α := {T(A_ty)}))", args, env, tvar_map)
            except Exception:
                pass

        if nm in DIRECT:
            return self._apply(DIRECT[nm], args, env, tvar_map)

        # ---- Authored / local constant ----
        if nm in self.const_qname:
            q = self.const_qname[nm]
            # Special case: polymorphic constants with 0 args whose type needs annotation
            if not args and nm in (
                "Kernel_Config.maxIRQ", "Platform.AARCH64.maxIRQ",
                "Machine_Word_64_Basics.word_size", "Machine_Word_64_Basics.word_size_bits",
                "Structures_A.MIN_REFILLS", "Structures_A.min_sched_context_bits",
                "Structures_A.refill_size_bytes", "Structures_A.sc_sporadic_flag",
                "Time.time_buffer_const", "Deterministic_A.state_ext_class.ext_init",
                "Structures_A.state.state_ext",
            ):
                return f"({q} : {T(cty)})"
            if not args and (nm.endswith(".get_tcb") or nm.endswith(".reschedule_required")):
                return f"({q} : {T(cty)})"
            return self._apply(q, args, env, tvar_map)

        raise ValueError(f"Unmapped HOL constant: {nm} :: {cty}")

    def _word_w(self, ty, tvar_map):
        if ty[:2] == ["Type", "Word.word"]:
            n = hol_numeral_type(ty[2][0])
            if n is not None:
                return str(n)
            if ty[2][0][0] in ("TFree", "TVar"):
                return tvar_map.get(ty[2][0][1], "w_" + clean_tvar(ty[2][0][1]))
        raise ValueError(f"Expected Word.word type, got {ty}")

    def _apply(self, head_str, args, env, tvar_map):
        if not args:
            return head_str
        a_strs = " ".join(self.emit_term(a, env, tvar_map) for a in args)
        return f"({head_str} {a_strs})"

    def emit_term(self, term, env, tvar_map) -> str:
        tag = term[0]
        if tag == "Bound":
            idx = term[1]
            return env[len(env) - 1 - idx]
        if tag == "Free":
            return clean_var(term[1])
        if tag == "Var":
            return clean_var(term[1] + (f"_{term[2]}" if term[2] else ""))
        if tag == "Abs":
            vname, vty, body = term[1], term[2], term[3]
            used = set(env)
            lname = clean_var(vname, used)
            ty_s = self.emit_type(vty, tvar_map)
            body_s = self.emit_term(body, env + [lname], tvar_map)
            return f"(fun ({lname} : {ty_s}) => {body_s})"
        if tag == "Const":
            return self.emit_const_app(term[1], term[2], [], env, tvar_map)
        if tag == "App":
            head, args = unapply(term)
            if head[0] == "Const":
                return self.emit_const_app(head[1], head[2], args, env, tvar_map)
            h_s = self.emit_term(head, env, tvar_map)
            a_s = " ".join(self.emit_term(a, env, tvar_map) for a in args)
            return f"({h_s} {a_s})"
        raise ValueError(f"Unknown term tag: {term}")

    def emit_pattern(self, pat, var_map):
        """Emit a Lean pattern from a HOL spec_rule LHS argument."""
        tag = pat[0]
        if tag in ("Free", "Var"):
            key = (tag, pat[1], pat[2] if tag == "Var" else 0)
            if key in var_map:
                return var_map[key]
            used = set(var_map.values())
            v = clean_var(pat[1], used)
            var_map[key] = v
            return v
        if tag == "Const":
            nm = pat[1]
            if nm == "HOL.True": return "true"
            if nm == "HOL.False": return "false"
            if nm == "Product_Type.Unity": return "()"
            if nm == "Option.option.None": return "Option.none"
            if nm == "List.list.Nil": return "List.nil"
            if nm in self.const_qname:
                return self.const_qname[nm]
            raise ValueError(f"Unknown pattern const: {nm}")
        if tag == "App":
            head, args = unapply(pat)
            if head[0] != "Const":
                raise ValueError(f"Non-const pattern head: {pat}")
            nm = head[1]
            if nm == "Product_Type.Pair" and len(args) == 2:
                return f"({self.emit_pattern(args[0], var_map)}, {self.emit_pattern(args[1], var_map)})"
            if nm == "List.list.Cons" and len(args) == 2:
                return f"({self.emit_pattern(args[0], var_map)} :: {self.emit_pattern(args[1], var_map)})"
            if nm == "Option.option.Some" and len(args) == 1:
                return f"(Option.some {self.emit_pattern(args[0], var_map)})"
            if nm == "Sum_Type.Inl" and len(args) == 1:
                return f"(Sum.inl {self.emit_pattern(args[0], var_map)})"
            if nm == "Sum_Type.Inr" and len(args) == 1:
                return f"(Sum.inr {self.emit_pattern(args[0], var_map)})"
            if nm in self.const_qname:
                ps = " ".join(self.emit_pattern(a, var_map) for a in args)
                return f"({self.const_qname[nm]} {ps})"
            raise ValueError(f"Unknown pattern app const: {nm}")
        raise ValueError(f"Unsupported pattern node: {pat}")

    def emit_pat_term(self, term, env, tvar_map, var_map):
        """Emit RHS of a spec_rule where Free/Var map via var_map."""
        tag = term[0]
        if tag in ("Free", "Var"):
            key = (tag, term[1], term[2] if tag == "Var" else 0)
            if key in var_map:
                return var_map[key]
            return clean_var(term[1])
        if tag == "Bound":
            return env[len(env) - 1 - term[1]]
        if tag == "Abs":
            vname, vty, body = term[1], term[2], term[3]
            used = set(env) | set(var_map.values())
            lname = clean_var(vname, used)
            ty_s = self.emit_type(vty, tvar_map)
            body_s = self.emit_pat_term(body, env + [lname], tvar_map, var_map)
            return f"(fun ({lname} : {ty_s}) => {body_s})"
        if tag == "Const":
            return self.emit_const_app(term[1], term[2], [], env, tvar_map)
        if tag == "App":
            head, args = unapply(term)
            if head[0] == "Const":
                # Emit args using emit_pat_term by temporarily overriding emit_term?
                # Cleaner: pass a small wrapper or handle var_map directly!
                return self._emit_const_app_pat(head[1], head[2], args, env, tvar_map, var_map)
            h_s = self.emit_pat_term(head, env, tvar_map, var_map)
            a_s = " ".join(self.emit_pat_term(a, env, tvar_map, var_map) for a in args)
            return f"({h_s} {a_s})"
        raise ValueError(f"Unknown term tag: {term}")

    def _emit_const_app_pat(self, nm, cty, args, env, tvar_map, var_map):
        orig = self.emit_term
        self.emit_term = lambda t, e, tm: self.emit_pat_term(t, e, tm, var_map)
        try:
            return self.emit_const_app(nm, cty, args, env, tvar_map)
        finally:
            self.emit_term = orig

    def emit_datatype(self, dt_hol):
        thy, dt_lean, tparams, ctors = self.datatypes[dt_hol]
        short = dt_lean.rsplit(".", 1)[-1]
        tp_map = {tv: clean_tvar(tv) for tv in tparams}
        tp_bind = " ".join(f"({clean_tvar(tv)} : Type)" for tv in tparams)
        lines = [f"inductive {short}" + (f" {tp_bind}" if tp_bind else "") + " where"]
        for cnm, cshort, doms, _ in ctors:
            if not doms:
                lines.append(f"  | {esc(cshort)}")
            else:
                args_s = " ".join(f"(a{i} : {self.emit_type(d, tp_map)})" for i, d in enumerate(doms))
                lines.append(f"  | {esc(cshort)} {args_s}")
        # Nonempty instance (using first constructor with holUndefined args)
        c0_nm, c0_short, c0_doms, _ = ctors[0]
        inst_bind = " ".join(f"{{{clean_tvar(tv)} : Type}} [Nonempty {clean_tvar(tv)}]" for tv in tparams)
        dt_app = f"({short} {' '.join(clean_tvar(tv) for tv in tparams)})" if tparams else short
        c0_args = " ".join("holUndefined" for _ in c0_doms)
        c0_expr = f"{short}.{esc(c0_short)}" + (f" {c0_args}" if c0_args else "")
        lines.append(f"instance" + (f" {inst_bind}" if inst_bind else "") + f" : Nonempty {dt_app} := ⟨{c0_expr}⟩")

        # case_<dt> helper
        dt_base = dt_hol.rsplit(".", 1)[-1]
        case_name = esc("case_" + dt_base)
        case_bind = (" ".join(f"{{{clean_tvar(tv)} : Type}}" for tv in tparams) + " ") if tparams else ""
        fn_params = []
        for idx, (_, cshort, doms, _) in enumerate(ctors):
            if not doms:
                fn_params.append(f"(f{idx} : r_ty)")
            else:
                ft = " → ".join([self.emit_type(d, tp_map) for d in doms] + ["r_ty"])
                fn_params.append(f"(f{idx} : {ft})")
        lines.append(f"def {case_name} {case_bind}{{r_ty : Type}} {' '.join(fn_params)} : {dt_app} → r_ty")
        for idx, (_, cshort, doms, _) in enumerate(ctors):
            if not doms:
                lines.append(f"  | .{esc(cshort)} => f{idx}")
            else:
                vs = " ".join(f"x{i}" for i in range(len(doms)))
                lines.append(f"  | .{esc(cshort)} {vs} => f{idx} {vs}")
        return "\n".join(lines)

    def emit_record(self, rec_hol):
        thy, ext_lean, parent_hol, tparams, fields = self.records[rec_hol]
        short = rec_hol.rsplit(".", 1)[-1]
        ext_short = esc(short + "_ext")
        tp_map = {tv: clean_tvar(tv) for tv in tparams}
        tp_bind = " ".join(f"({clean_tvar(tv)} : Type)" for tv in tparams)
        bind_hdr = f"{tp_bind} (more : Type)" if tp_bind else "(more : Type)"
        lines = [f"structure {ext_short} {bind_hdr} where"]
        for fnm, fshort, fty in fields:
            lines.append(f"  {esc(fshort)} : {self.emit_type(fty, tp_map)}")
        lines.append("  more : more")

        # Nonempty instance
        tp_inst = " ".join(f"{{{clean_tvar(tv)} : Type}} [Nonempty {clean_tvar(tv)}]" for tv in tparams)
        inst_hdr = f"{tp_inst} {{more : Type}} [Nonempty more]" if tp_inst else "{more : Type} [Nonempty more]"
        ext_app = f"({ext_short} {' '.join(clean_tvar(tv) for tv in tparams)} more)" if tparams else f"({ext_short} more)"
        u_args = " ".join(["holUndefined"] * (len(fields) + 1))
        lines.append(f"instance {inst_hdr} : Nonempty {ext_app} := ⟨{ext_short}.mk {u_args}⟩")

        # Abbrev + truncate/extend/fields + updates
        if parent_hol is None:
            ab_bind = f" {tp_bind}" if tp_bind else ""
            ext_unit = f"{ext_short} {' '.join(clean_tvar(tv) for tv in tparams)} Unit" if tparams else f"{ext_short} Unit"
            lines.append(f"abbrev {esc(short)}{ab_bind} := {ext_unit}")
            tp_imp = " ".join(f"{{{clean_tvar(tv)} : Type}}" for tv in tparams)
            imp_more = f"{tp_imp} {{more : Type}}" if tp_imp else "{more : Type}"
            lines.append(f"def {esc(short)}.truncate {imp_more} (r : {ext_app}) : {ext_unit} := {{ r with more := () }}")
            lines.append(f"def {esc(short)}.extend {imp_more} (r : {ext_unit}) (m : more) : {ext_app} := {{ r with more := m }}")
            for fnm, fshort, fty in fields:
                fty_s = self.emit_type(fty, tp_map)
                lines.append(
                    f"def {esc(short)}.{esc(fshort + '_update')} {imp_more} (g : {fty_s} → {fty_s}) (r : {ext_app}) : {ext_app} := "
                    f"{{ r with {esc(fshort)} := g r.{esc(fshort)} }}"
                )
        else:
            p_ext_q = self.records[parent_hol][1]
            ab_bind = f" {tp_bind}" if tp_bind else ""
            ext_unit = f"({ext_short} {' '.join(clean_tvar(tv) for tv in tparams)} Unit)" if tparams else f"({ext_short} Unit)"
            lines.append(f"abbrev {esc(short)}{ab_bind} := {p_ext_q} {ext_unit}")
            tp_imp = " ".join(f"{{{clean_tvar(tv)} : Type}}" for tv in tparams)
            imp_more = f"{tp_imp} {{more : Type}}" if tp_imp else "{more : Type}"
            child_full = f"({p_ext_q} {ext_app})"
            f_params = " ".join(f"(a{i} : {self.emit_type(fty, tp_map)})" for i, (_, _, fty) in enumerate(fields))
            a_vars = " ".join(f"a{i}" for i in range(len(fields)))
            lines.append(
                f"def {esc(short)}.fields" + (f" {tp_imp}" if tp_imp else "") + f" {f_params} : {ext_unit} := "
                f"{ext_short}.mk {a_vars} ()"
            )
            for fnm, fshort, fty in fields:
                fty_s = self.emit_type(fty, tp_map)
                lines.append(
                    f"def {esc(short)}.{esc(fshort)} {imp_more} (r : {child_full}) : {fty_s} := r.more.{esc(fshort)}"
                )
                lines.append(
                    f"def {esc(short)}.{esc(fshort + '_update')} {imp_more} (g : {fty_s} → {fty_s}) (r : {child_full}) : {child_full} := "
                    f"{{ r with more := {{ r.more with {esc(fshort)} := g r.more.{esc(fshort)} }} }}"
                )
        return "\n".join(lines)

    def emit_state_ext_class(self):
        """Emit Deterministic_A.state_ext_class with its exact 6 methods."""
        lines = [
            "class state_ext_class (Z : Type) where",
            "  ext_init : Z",
            "  select_switch : Z → Bool",
            "  unwrap_ext : L4vRefA64.Spec.Structures_A.state Z → L4vRefA64.Spec.Structures_A.state det_ext",
            "  wrap_ext : (det_ext → det_ext) → Z → Z",
            "  wrap_ext_bool : HolNonDet (L4vRefA64.Spec.Structures_A.state det_ext) Bool → HolNonDet (L4vRefA64.Spec.Structures_A.state Z) Bool",
            "  wrap_ext_op : HolNonDet (L4vRefA64.Spec.Structures_A.state det_ext) Unit → HolNonDet (L4vRefA64.Spec.Structures_A.state Z) Unit",
        ]
        return "\n".join(lines)

    def emit_constant_def(self, nm):
        r = self.hol_decls[nm]
        cls = r.get("classification")
        cty = self.const_types.get(nm)
        entries = r["entries"]
        short = self.const_qname[nm].removeprefix(f"L4vRefA64.Spec.{short_thy(r['theory'])}.")

        # Opaque / consts' / axiomatization (no definition, no spec_rule)
        df_es = [e for e in entries if e[0] == "definition"]
        sr_es = [e for e in entries if e[0] == "spec_rule" and not self.read_at(e[1]).get("body_omitted")]

        if not df_es and not sr_es:
            if cls == "declared_or_abbreviated_constant":
                # Check if `constant` entry carries an Isabelle `abbreviation` RHS
                const_es = [e for e in entries if e[0] == "constant"]
                abbr_rhs = None
                if const_es:
                    abbr_rhs = self.read_at(const_es[0][1])["entry"].get("abbreviation")
                if abbr_rhs is not None:
                    tvars = {}
                    collect_tvars(cty, tvars)
                    collect_term_tvars(abbr_rhs, tvars)
                    b_str, tm, _ = self.build_tvar_binders(tvars)
                    body_s = self.emit_term(abbr_rhs, [], tm)
                    ty_s = self.emit_type(cty, tm)
                    hdr = f"def {short}" + (f" {b_str}" if b_str else "") + f" : {ty_s} :="
                    return f"{hdr}\n  {body_s}"
                tvars = {}
                collect_tvars(cty, tvars)
                b_str, tm, _ = self.build_tvar_binders(tvars)
                if b_str:
                    return f"-- polymorphic decl {nm} (expanded by Isabelle kernel)"
                return f"opaque {short} : {self.emit_type(cty, tm)}"
            return None

        # Decide whether to emit from raw `definition` or from `spec_rule`s
        use_raw_def = False
        if nm in self.recursive_functions or nm in self.extra_defs or not sr_es:
            use_raw_def = True
        else:
            # Check if raw definition is a plain_def (no _sumC, no rec_/corec_/ctor_)
            if df_es:
                p0 = self.read_at(df_es[0][1])["propositions"][0]
                cs = set()
                collect_term_consts(p0, cs)
                if not any(c.endswith("_sumC") or ".rec_" in c or ".corec_" in c or ".ctor_rec_" in c or ".ctor_fold_" in c for c in cs):
                    # Check if single spec_rule has no constructor pattern matching
                    sr_props = []
                    for e in sr_es:
                        sr_props.extend(self.read_at(e[1]).get("propositions") or [])
                    if len(sr_props) == 1:
                        use_raw_def = True

        if use_raw_def and df_es:
            p = self.read_at(df_es[0][1])["propositions"][0]
            # Strip Pure.eq or HOL.Trueprop (HOL.eq lhs rhs)
            lhs, rhs = self._split_eq(p)
            head, lhs_args = unapply(lhs)
            # Collect tvars from both cty (or head type) and rhs, unifying sorts from cty
            tvars = {}
            head_ty = head[2] if head[0] == "Const" else cty
            collect_tvars(head_ty, tvars)
            unify_type_sorts(head_ty, cty, tvars)
            collect_term_tvars(rhs, tvars)
            b_str, tm, _ = self.build_tvar_binders(tvars)
            # Handle LHS free args if any
            if not lhs_args:
                body_s = self.emit_term(rhs, [], tm)
                ty_s = self.emit_type(head_ty, tm)
                hdr = f"def {short}" + (f" {b_str}" if b_str else "") + f" : {ty_s} :="
                return f"{hdr}\n  {body_s}"
            else:
                var_map = {}
                arg_binders = []
                for a in lhs_args:
                    v = self.emit_pattern(a, var_map)
                    aty = self.emit_type(a[-1], tm)
                    arg_binders.append(f"({v} : {aty})")
                body_s = self.emit_pat_term(rhs, [], tm, var_map)
                _, ret_ty = fun_domains_and_ret(head_ty)
                # Compute remaining type after lhs_args
                cur_ty = head_ty
                for _ in lhs_args:
                    cur_ty = cur_ty[2][1]
                hdr = f"def {short}" + (f" {b_str}" if b_str else "") + " " + " ".join(arg_binders) + f" : {self.emit_type(cur_ty, tm)} :="
                return f"{hdr}\n  {body_s}"

        # Multi-equation spec_rule pattern match
        sr_props = []
        for e in sr_es:
            sr_props.extend(self.read_at(e[1]).get("propositions") or [])
        # Axiomatized constants (like MachineTypes.irq_oracle, time_oracle) have empty or non-equation spec_rules
        if not df_es:
            def _is_eq_prop(p):
                t = p
                if isinstance(t, list) and t[0] == "App" and t[1][:2] == ["Const", "HOL.Trueprop"]:
                    t = t[2]
                return (isinstance(t, list) and t[0] == "App" and t[1][0] == "App"
                        and t[1][1][0] == "Const" and t[1][1][1] in ("HOL.eq", "Pure.eq"))
            if not sr_props or not all(_is_eq_prop(p) for p in sr_props):
                tvars = {}
                collect_tvars(cty, tvars)
                _, tm, _ = self.build_tvar_binders(tvars)
                return f"opaque {short} : {self.emit_type(cty, tm)}"
        # If the first spec_rule has all-variable LHS args (e.g. datatype selectors/discriminators
        # whose first spec_rule is `sel x = case_T ... x` followed by per-constructor simp rules),
        # keep only that first defining equation so Lean does not reject the redundant simp rules.
        if len(sr_props) > 1:
            lhs0, _ = self._split_eq(sr_props[0])
            _, args0 = unapply(lhs0)
            if args0 and all(isinstance(a, list) and a and a[0] in ("Free", "Var") for a in args0):
                sr_props = [sr_props[0]]
        tvars = {}
        collect_tvars(cty, tvars)
        for p in sr_props:
            lhs_p, _ = self._split_eq(p)
            hd_p, _ = unapply(lhs_p)
            if hd_p[0] == "Const":
                collect_tvars(hd_p[2], tvars)
                unify_type_sorts(hd_p[2], cty, tvars)
            collect_term_tvars(p, tvars)
        b_str, tm, _ = self.build_tvar_binders(tvars)

        arms = []
        kernel_patterns = []
        max_arity = 0
        for p in sr_props:
            lhs, rhs = self._split_eq(p)
            _, lhs_args = unapply(lhs)
            max_arity = max(max_arity, len(lhs_args))

        # Check if all arms have the same arity; if not, eta-expand shorter arms
        for p in sr_props:
            lhs, rhs = self._split_eq(p)
            _, lhs_args = unapply(lhs)
            var_map = {}
            pats = [self.emit_pattern(a, var_map) for a in lhs_args]
            rhs_s = self.emit_pat_term(rhs, [], tm, var_map)
            # If fewer args than max_arity, bind extra vars and apply
            if len(pats) < max_arity:
                extras = [f"_ea{k}" for k in range(max_arity - len(pats))]
                pats.extend(extras)
                rhs_s = f"({rhs_s} {' '.join(extras)})"
            arms.append((pats, rhs_s))
            kernel_patterns.append(lhs_args + [None] * (max_arity - len(lhs_args)))

        # Determine if fallback wildcard is needed (safe to check for nonexhaustive primrecs & partial selectors)
        if self.is_x64:
            domains, _ = fun_domains_and_ret(cty)
            needs_fallback = not self._patterns_total(domains[:max_arity], kernel_patterns)
        else:
            needs_fallback = self._needs_wildcard(nm, arms, max_arity)

        ty_s = self.emit_type(cty, tm)
        hdr = f"def {short}" + (f" {b_str}" if b_str else "") + f" : {ty_s}"
        lines = [hdr]
        for pats, rhs_s in arms:
            lines.append(f"  | {', '.join(pats)} => {rhs_s}")
        if needs_fallback:
            wilds = ", ".join("_" for _ in range(max_arity))
            lines.append(f"  | {wilds} => holUndefined")
        return "\n".join(lines)

    def _pattern_constructors(self, ty):
        if ty[0] != "Type":
            return []
        name, args = ty[1:]
        if name in self.datatypes:
            return [(ctor, fields) for ctor, _, fields, _ in self.datatypes[name][3]]
        if name == "Product_Type.prod":
            return [("Product_Type.Pair", args)]
        if name == "Product_Type.unit":
            return [("Product_Type.Unity", [])]
        if name == "HOL.bool":
            return [("HOL.True", []), ("HOL.False", [])]
        if name == "Option.option":
            return [("Option.option.None", []), ("Option.option.Some", args)]
        if name == "List.list":
            return [("List.list.Nil", []), ("List.list.Cons", [args[0], ty])]
        if name == "Sum_Type.sum":
            return [("Sum_Type.Inl", args[:1]), ("Sum_Type.Inr", args[1:])]
        return []

    def _patterns_total(self, domains, rows):
        """Check coverage by splitting typed constructor patterns."""
        def variable(pattern):
            return pattern is None or pattern[0] in ("Free", "Var")

        if not rows:
            return False
        if any(all(map(variable, row)) for row in rows):
            return True
        # An unconstrained first column can be dropped. It may have a recursive datatype.
        if all(variable(row[0]) for row in rows):
            return self._patterns_total(domains[1:], [row[1:] for row in rows])
        constructors = self._pattern_constructors(domains[0])
        if not constructors:
            return self._patterns_total(domains[1:], [row[1:] for row in rows if variable(row[0])])
        for ctor, fields in constructors:
            cases = []
            for pattern, *rest in rows:
                if variable(pattern):
                    cases.append([None] * len(fields) + rest)
                    continue
                head, args = unapply(pattern)
                if head[:2] == ["Const", ctor] and len(args) == len(fields):
                    cases.append(args + rest)
            if not self._patterns_total(fields + domains[1:], cases):
                return False
        return True

    def _needs_wildcard(self, nm, arms, arity):
        if arity == 0:
            return False
        # If any arm is already all-variable/wildcard on all positions, no fallback needed
        for pats, _ in arms:
            if all("(" not in p and "." not in p and p not in ("true", "false", "()") for p in pats):
                return False
        # Check if single-arg constructor match covers all constructors of its datatype
        if arity == 1:
            doms, _ = fun_domains_and_ret(self.const_types[nm])
            d0 = doms[0]
            if d0[0] == "Type" and d0[1] in self.datatypes:
                nctors = len(self.datatypes[d0[1]][3])
                # Count distinct top-level constructors in arms
                top_ctors = set()
                for pats, _ in arms:
                    p0 = pats[0].lstrip("(").split()[0]
                    top_ctors.add(p0)
                if len(top_ctors) >= nctors:
                    return False
        # For known exhaustive multi-arg functions (`fast_finalise`, `finalise_cap`, `same_region_as`,
        # `arch_same_region_as`, `default_cap`, `make_fault_msg`, `handle_fault_reply`, `make_arch_fault_msg`,
        # `invoke_tcb`, `perform_invocation`, `handle_event`, `get_extra_cptrs`, `get_receive_slots`,
        # `transfer_caps_loop`, `update_ep_queue`, `List_Lib.*`, `handle_hypervisor_fault`,
        # `arch_invoke_irq_control`, `arch_invoke_irq_handler`, `invoke_irq_control`, `invoke_irq_handler`,
        # `is_*` discriminators):
        exhaustive_prefixes = (
            "List_Lib.", "Structures_A.is_", "Arch_Structs_A.AARCH64_A.arch_cap.is_",
            "Arch_Structs_A.AARCH64_A.arch_kernel_obj.is_", "Arch_Structs_A.AARCH64_A.pte.is_",
            "Structures_A.ntfn.is_", "Structures_A.cap.is_",
            "Structures_A.endpoint.ep_queue", "Structures_A.ntfn.ntfn_queue",
            "ArchInvocation_A.AARCH64_A.page_table_invocation.pt_inv_",
            "ArchInvocation_A.AARCH64_A.vcpu_invocation.vcpu_inv_vcpu",
            "Arch_Structs_A.AARCH64_A.asid_pool_entry.ap_vspace",
        )
        exhaustive_exact = {
            "CSpace_A.fast_finalise", "CSpace_A.finalise_cap", "CSpace_A.same_region_as",
            "ArchCSpace_A.AARCH64_A.arch_same_region_as", "ArchCSpace_A.X64_A.arch_same_region_as",
            "Retype_A.default_cap",
            "Ipc_A.make_fault_msg", "Ipc_A.handle_fault_reply", "ArchFault_A.AARCH64_A.make_arch_fault_msg",
            "Tcb_A.invoke_tcb", "Syscall_A.perform_invocation", "Syscall_A.handle_event",
            "Ipc_A.get_extra_cptrs", "CSpace_A.get_receive_slots", "Ipc_A.transfer_caps_loop",
            "IpcCancel_A.update_ep_queue", "Hypervisor_A.AARCH64_A.handle_hypervisor_fault",
            "Hypervisor_A.X64_A.handle_hypervisor_fault",
            "ArchVSpace_A.X64_A.create_mapping_entries", "ArchVSpace_A.X64_A.ensure_safe_mapping",
            "Arch_A.AARCH64_A.arch_invoke_irq_control", "ArchInterrupt_A.AARCH64_A.arch_invoke_irq_handler",
            "Interrupt_A.invoke_irq_control", "Interrupt_A.invoke_irq_handler",
            "Arch_Structs_A.AARCH64_A.aobj_ref", "Arch_Structs_A.AARCH64_A.arch_cap_is_device",
            "Arch_Structs_A.AARCH64_A.arch_kobj_size", "Arch_Structs_A.AARCH64_A.arch_obj_size",
            "CSpace_A.cap_delete", "CSpace_A.finalise_slot", "CSpace_A.isCTEDeleteCall",
            "CSpace_A.slot_rdcall", "CSpace_A.exposed_rdcall",
            "ExceptionTypes_A.msg_from_lookup_failure", "ExceptionTypes_A.msg_from_syscall_error",
            "Structures_A.ipc_queued_thread_state", "Structures_A.message_info_to_data",
            "Structures_A.obj_bits", "Structures_A.obj_refs", "Structures_A.runnable",
            "Structures_A.reply_object",
        }
        if nm in exhaustive_exact or any(nm.startswith(p) for p in exhaustive_prefixes):
            return False
        return True

    def _split_eq(self, prop):
        t = prop
        if isinstance(t, list) and t[0] == "App" and t[1][:2] == ["Const", "HOL.Trueprop"]:
            t = t[2]
        if (isinstance(t, list) and t[0] == "App" and t[1][0] == "App"
                and t[1][1][0] == "Const" and t[1][1][1] in ("HOL.eq", "Pure.eq")):
            return t[1][2], t[2]
        raise ValueError(f"Expected equality proposition, got: {str(prop)[:200]}")

    def emit_all(self):
        spec_dir = self.out / self.lean_namespace / "Spec"
        spec_dir.mkdir(parents=True, exist_ok=True)

        # Group emitted symbols by theory
        by_thy = defaultdict(list)
        for nm in self.emit_names:
            by_thy[self.sym_theory[nm]].append(nm)

        # Topological sort of theories that have emitted symbols
        active_thys = set(by_thy.keys())
        visited, order = set(), []

        def visit_thy(t):
            if t in visited:
                return
            visited.add(t)
            for p in self.thy_parents.get(t, []):
                if p in active_thys:
                    visit_thy(p)
            order.append(t)

        for t in sorted(active_thys):
            visit_thy(t)

        # Also add transitive import edges based on actual emitted references so
        # no missing import can ever happen (e.g., if a theory wasn't a direct parent in inventory)
        emitted_mods = []
        for thy in order:
            sthy = short_thy(thy)
            items = by_thy[thy]
            # Partition items in this theory:
            # 1. typedecl (machine_state_rest)
            # 2. datatypes (topo-sorted by type deps within theory)
            # 3. records (topo-sorted by parent & field type deps within theory)
            # 4. Deterministic_A.state_ext_class (if Deterministic_A)
            # 5. constants / defs (topo-sorted by Const deps within theory)
            dts = [nm for nm in items if nm in self.datatypes]
            recs = [nm for nm in items if nm in self.records]
            defs = [
                nm for nm in items
                if nm in self.const_types
                and nm not in self.ctor_to_dt
                and nm not in self.rec_derived_consts
                and nm != "Deterministic_A.state_ext_class"
                and not nm.startswith("Deterministic_A.state_ext_class.")
            ]

            # Topo-sort datatypes + records together (records can reference datatypes and vice versa)
            type_items = dts + recs
            type_set = set(type_items)
            type_deps = defaultdict(set)
            for nm in dts:
                for _, _, doms, _ in self.datatypes[nm][3]:
                    for d in doms:
                        self._collect_local_type_deps(d, type_set, type_deps[nm])
            for nm in recs:
                _, _, parent_hol, _, fields = self.records[nm]
                if parent_hol in type_set:
                    type_deps[nm].add(parent_hol)
                for _, _, fty in fields:
                    self._collect_local_type_deps(fty, type_set, type_deps[nm])
            ordered_types = self._topo(type_items, type_deps)

            # Topo-sort defs by Const dependencies within this theory (and put HolEnum lists first)
            def_set = set(defs)
            enum_const_to_dt = {v: k for k, v in self.enums.items()}
            local_enums = [nm for nm in defs if nm in enum_const_to_dt]
            def_deps = defaultdict(set)
            for nm in defs:
                if nm not in enum_const_to_dt:
                    for en in local_enums:
                        def_deps[nm].add(en)
                r = self.hol_decls[nm]
                cs = set()
                for e in r["entries"]:
                    if e[0] in ("definition", "spec_rule"):
                        rec = self.read_at(e[1])
                        if not rec.get("body_omitted"):
                            for p in rec.get("propositions") or []:
                                collect_term_consts(p, cs)
                    elif e[0] == "constant":
                        abbr = self.read_at(e[1])["entry"].get("abbreviation")
                        if abbr is not None:
                            collect_term_consts(abbr, cs)
                for c in cs:
                    if c in def_set and c != nm:
                        def_deps[nm].add(c)
            ordered_defs = self._topo(defs, def_deps)

            # Render body blocks
            blocks = []
            if self.machine_state_rest in items:
                blocks.append(
                    "opaque machine_state_rest_type : { T : Type // Nonempty T } := ⟨Unit, ⟨()⟩⟩\n"
                    "def machine_state_rest : Type := machine_state_rest_type.1\n"
                    "instance : Nonempty machine_state_rest := machine_state_rest_type.2"
                )
            for nm in ordered_types:
                if nm in self.datatypes:
                    blocks.append(self.emit_datatype(nm))
                else:
                    blocks.append(self.emit_record(nm))
            if thy == "ASpec.Deterministic_A":
                blocks.append(self.emit_state_ext_class())

            # Emit defs + HolEnum instances + state_ext_class instances
            enum_const_to_dt = {v: k for k, v in self.enums.items()}
            for nm in ordered_defs:
                code = self.emit_constant_def(nm)
                if code:
                    blocks.append(code)
                if nm in enum_const_to_dt:
                    dt_q = self.type_qname[enum_const_to_dt[nm]]
                    cq = self.const_qname[nm]
                    blocks.append(f"instance : HolEnum {dt_q} where enumList := {cq}")

            if thy == "ASpec.Deterministic_A":
                blocks.append(
                    "instance : state_ext_class Unit where\n"
                    "  ext_init := ext_init_unit\n"
                    "  select_switch := select_switch_unit\n"
                    "  unwrap_ext := unwrap_ext_unit\n"
                    "  wrap_ext := wrap_ext_unit\n"
                    "  wrap_ext_bool := wrap_ext_bool_unit\n"
                    "  wrap_ext_op := wrap_ext_op_unit\n\n"
                    "instance : state_ext_class det_ext where\n"
                    "  ext_init := ext_init_det_ext_ext\n"
                    "  select_switch := select_switch_det_ext_ext\n"
                    "  unwrap_ext := unwrap_ext_det_ext_ext\n"
                    "  wrap_ext := wrap_ext_det_ext_ext\n"
                    "  wrap_ext_bool := wrap_ext_bool_det_ext_ext\n"
                    "  wrap_ext_op := wrap_ext_op_det_ext_ext"
                )

            body_text = "\n\n".join(blocks)

            # Determine exact imports by scanning `L4vRefA64.Spec.<Other>.` in body_text
            import_set = set()
            for p in self.thy_parents.get(thy, []):
                if p in active_thys and p != thy:
                    import_set.add(short_thy(p))
            for other in active_thys:
                ost = short_thy(other)
                if ost != sthy and f"L4vRefA64.Spec.{ost}." in body_text:
                    import_set.add(ost)

            hdr = [
                f"-- AUTO-GENERATED BY tools/emit_l4v_ref.py FROM aspec-full.jsonl ({thy}) — DO NOT EDIT",
                "import L4vRefA64.PrimX64" if self.is_x64 else "import L4vRefA64.Prim",
            ]
            for imp in sorted(import_set):
                hdr.append(f"import L4vRefA64.Spec.{imp}")
            if self.is_x64 and thy == "ASpec.ArchVSpace_A":
                # The checked 9-bit range and nested translations in flush_table
                # exceed Lean's default elaboration depth.
                hdr.append("set_option maxRecDepth 2048")
            hdr.extend([
                "",
                "set_option linter.unusedVariables false",
                "set_option linter.unusedSectionVars false",
                "",
                f"namespace L4vRefA64.Spec.{sthy}",
                "open L4vRefA64.Prim",
                "open Classical",
                "noncomputable section",
                "",
            ])
            ftr = ["", "end", f"end L4vRefA64.Spec.{sthy}", ""]
            out_file = spec_dir / f"{sthy}.lean"
            source = "\n".join(hdr) + body_text + "\n".join(ftr)
            out_file.write_text(source.replace("L4vRefA64", self.lean_namespace))
            emitted_mods.append(sthy)

        # Write root umbrella L4vRefA64/Spec.lean
        root_lines = [
            "-- AUTO-GENERATED BY tools/emit_l4v_ref.py — DO NOT EDIT",
            *[f"import L4vRefA64.Spec.{m}" for m in emitted_mods],
            "",
        ]
        (self.out / self.lean_namespace / "Spec.lean").write_text("\n".join(root_lines).replace("L4vRefA64", self.lean_namespace))
        print(f"Emitted {len(emitted_mods)} modules under {spec_dir} + {self.lean_namespace}/Spec.lean")

    def _collect_local_type_deps(self, ty, local_set, out):
        if not isinstance(ty, list) or not ty:
            return
        if ty[0] == "Type":
            nm = ty[1]
            if nm in local_set:
                out.add(nm)
            if nm in self.rec_ext_types and self.rec_ext_types[nm] in local_set:
                out.add(self.rec_ext_types[nm])
            for ch in ty[2]:
                self._collect_local_type_deps(ch, local_set, out)

    def _topo(self, items, deps):
        visited, res = set(), []
        item_set = set(items)

        def dfs(x):
            if x in visited:
                return
            visited.add(x)
            for d in sorted(deps.get(x, ())):
                if d in item_set:
                    dfs(d)
            res.append(x)

        for x in sorted(items):
            dfs(x)
        return res


def main():
    ev = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("a64-equivalence/evidence")
    out = Path(sys.argv[2]) if len(sys.argv) > 2 else Path("a64-equivalence/l4v-ref-a64")
    arch = sys.argv[3] if len(sys.argv) > 3 else "AARCH64"
    if arch not in {"AARCH64", "X64"}:
        raise SystemExit(f"Unknown architecture: {arch}")
    em = Emitter(ev, out, arch)
    em.emit_all()


if __name__ == "__main__":
    main()
