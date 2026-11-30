#!/usr/bin/env python3
"""Generate AArch64 copies of the core-generic P2 guard modules from their x86_64 sources.

The x86_64 module `proofs/Fl4Proofs/P2/<Mod>.lean` is the single canonical source; this script writes
`proofs/Fl4ProofsA64/P2/<Mod>.lean` from it, re-elaborated against the AArch64 extraction (`Fl4CoreA64`).
The two extractions cannot share a Lean environment (they define the same root-level instance names, e.g.
`instDiscriminantExcIsize`), so a proof is reused by re-checking its text over the AArch64 definitions.

Rules (deterministic, applied in order to every module):
  * the renaming `fl4_core` -> `fl4_core_a64`, `Fl4Core.` -> `Fl4CoreA64.`, `Fl4Proofs.` -> `Fl4ProofsA64.`
    (imports, namespaces, opens) — `Fl4P2Base.*` and its namespace `Fl4Proofs.P2.Serial` are shared and
    left alone;
  * per-module rules in MODULES below: `imports` (an x86_64 import replaced by its AArch64 counterpart, or
    dropped with None), `subs` (a numeral that differs on AArch64; each replaced line is marked `-- a64:`),
    `text` (literal replacements, for an A64 delta that is not a numeral), `drop` (declarations left out of
    the A64 copy because their extracted bodies differ there: each named declaration's paragraph — the
    blank-line-separated block holding its header, with its docstring — is replaced by one
    `-- a64: dropped <name>` line; the block must declare that name only).
Each output starts with the stamp line `-- GENERATED from Fl4Proofs/P2/<Mod>.lean by port_p2_a64.py`.
Generated outputs are not hand-edited; they are excluded from the hand-written duplicate scan.

usage: port_p2_a64.py [--check] [PROOFS_DIR]     (PROOFS_DIR defaults to ./proofs)
  --check   regenerate in memory and fail (exit 1) if any output differs from the file on disk.
"""
import os
import re
import sys

STAMP = '-- GENERATED from Fl4Proofs/P2/%s.lean by port_p2_a64.py (do not edit; rerun the script)\n'

# Module -> rules. Order matters only for readability; each module is generated independently.
MODULES = {
    # Generic `E2E.Once` tools (no extracted code).
    'OnceGuard': {},
    'OnceTree': {},
    # Refill / SC callees and `switch_sched_context` (A64 bodies byte-identical to x86_64's).
    'AccessRefill': {},
    'AccessSwitch': {},
    # The tail of `switch_to` (`timer.earliest`, `set_next_interrupt`, `activate_thread`: bodies identical).
    # x86_64 `AccessIo`'s `NodeSt` / `set_thread_state.guardV` and the TCB word helpers are in A64 `AccessVcpu`.
    'AccessTail': {'imports': {'Fl4Proofs.P2.AccessIo': 'Fl4ProofsA64.P2.AccessVcpu'}},
    # Reply objects (`Reply.*`, `reply_unlink`, `reply_remove`, `clear_fault`: bodies identical). The
    # UnknownSyscall reply copy differs on AArch64 (`SYSCALL_MESSAGE`, `msg_register`, loop bodies) and is left out.
    'AccessReply': {
        'imports': {'Fl4Proofs.P2.AccessFault': 'Fl4ProofsA64.P2.AccessTail'},
        'drop': ['faults.copy_mrs_fault_reply_loop0.guard', 'faults.copy_mrs_fault_reply_loop1.guard',
                 'RdBuf', 'faults.copy_mrs_fault_reply.guard', 'faults.handle_fault_reply.guardU'],
        'text': [('Generic over the Arch instance. No premises.',
                  'Generic over the Arch instance. No premises.\n\n'
                  'AArch64 copy: the `copy_mrs_fault_reply` / `handle_fault_reply` lemmas are left out (their\n'
                  'AArch64 bodies differ: `SYSCALL_MESSAGE`, `msg_register`, the loop bodies).')],
    },
    # `RegionOK` / `UserOK` from P1's placement (AArch64 `ks::NODES` = 223488). AArch64 TCBs have seven cap slots
    # (`arch/aarch64/layout.rs`: `SLOT_HIGH_VSPACE` = 6, `NUM_SLOTS` = 7), so the TCB-slot / TCB-word boundary is
    # 224 (`7 * 32`; x86_64: 192, six slots): slot 6's words 192..223 are slot words, not TCB words.
    'OwnLayout': {
        'subs': [('13568', '223488'), ('192', '224')],
        'text': [('aligned inside TCBs (below offset 224) and `other` objects, and user memory off  -- a64: 192->224\n',
                  'aligned inside TCBs (below offset 224: seven slots on AArch64; x86_64: 192) and `other`\n'
                  'objects, and user memory off\n')],
    },
    # `StepOK` by kind of write (TCB offsets are the same on AArch64).
    'MoveOwn': {},
    # `PathObl.move` from a run on the checked store `gd` (`run_gd_mguard`, `gd_write_state`; no extracted code).
    'MoveSl': {},
    # `vmWd_notDecW` only (a `VmWd` word decides no owner; AArch64's `VmWd` in `P2/AccessVmAcc.lean` has x86_64's
    # statement). The VM-path theorems over x86_64 `VmFPre` / `IoRS` are AArch64's own (`P2/AccessVmObl.lean`).
    'AccessVmMv': {
        'imports': {'Fl4Proofs.P2.AccessVmObl': 'Fl4ProofsA64.P2.AccessVmTail'},
        'drop': ['vm_acc_gd', 'vm_move', 'vm_pathObl_mv'],
        'text': [('Premises: `RegionOK` [J], `UserOK` [J] of the layout;',
                  'AArch64 copy: `vmWd_notDecW` only; `vm_acc_gd`, `vm_move` and `vm_pathObl_mv` are AArch64\'s own\n'
                  '(`P2/AccessVmObl.lean`, over AArch64\'s `VmPre` / `VmRS` / `VmWS`).\n\n'
                  'Premises: `RegionOK` [J], `UserOK` [J] of the layout;')],
    },
    # The fast paths' tail `switch_to` (its own body is identical). AArch64 deltas: `TailPld` from the
    # hand-written A64 `P1/TailPld.lean` (x86_64 `P1/FastTailNvm.lean`'s bundle); `set_vm_root`'s read set
    # `VmRootR` (`P2/AccessVmRoot.lean`, x86_64 `RdVm`); `send_pending` reads and clears the second word
    # `IPI_PENDING_HI` (node offset 128), so the node offset sets `Oall` / `O2` gain 128.
    'AccessSwitchTo': {
        'imports': {'Fl4Proofs.P1.FastTailRR': 'Fl4ProofsA64.P1.TailPld',
                    'Fl4Proofs.P2.AccessVm': 'Fl4ProofsA64.P2.AccessVmRoot'},
        'text': [
            ('import Fl4ProofsA64.P2.AccessVmRoot  -- a64: x86_64 P2.AccessVm\n',
             'import Fl4ProofsA64.P2.AccessVmRoot  -- a64: x86_64 P2.AccessVm\n'
             'import Fl4ProofsA64.P1.QueueVsFin  -- a64: `vspace.set_vm_root.same` (x86_64: via P2.AccessVm)\n'),
            ("* `R` holds `set_vm_root d`'s words (`RdVm`),",
             "* `R` holds `set_vm_root d`'s words (`RdVm`; AArch64: `VmRootR`),"),
            ('Generic over the Arch instance up to `P0.ArchTotal` (P1\'s `.fp` lemmas). No\npremises.',
             'Generic over the Arch instance up to `P0.ArchTotal` (P1\'s `.fp` lemmas). No\npremises.\n\n'
             'AArch64 copy: `set_vm_root`\'s read set is `VmRootR` (`P2/AccessVmRoot.lean`); `send_pending`\n'
             'also reads and clears `IPI_PENDING_HI` (node offset 128), which joins the offset sets `Oall` / `O2`.'),
            ('(hRV : RdVm (L := L) R Y d)', '(hRV : VmRootR (L := L) R Y d)  -- a64: RdVm'),
            ('n = 80 ∨ n = 120\n  have hOsw',
             'n = 80 ∨ n = 120 ∨ n = 128  -- a64: IPI_PENDING_HI\n  have hOsw'),
            ('rcases hn with h | h | h | h | h | h | h <;> subst h <;> decide',
             'rcases hn with h | h | h | h | h | h | h | h <;> subst h <;> decide  -- a64: 128'),
            ('let O2 : Nat → Prop := fun n => n = 56 ∨ n = 80 ∨ n = 120\n',
             'let O2 : Nat → Prop := fun n => n = 56 ∨ n = 80 ∨ n = 120 ∨ n = 128  -- a64: IPI_PENDING_HI\n'),
            ('    intro n hn; rcases hn with h | h | h\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))\n',
             '    intro n hn; rcases hn with h | h | h | h  -- a64: 128\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))  -- a64: 120\n'
             '    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))  -- a64: 128\n'),
            ('    (by rw [n5]; exact (hNd _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING])).2)]\n',
             '    (by rw [n5]; exact (hNd _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI])).1)  -- a64\n'
             '    (by rw [n5]; exact (hNd _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING])).2)\n'
             '    (by rw [n5]; exact (hNd _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI])).2)]  -- a64\n'),
            ('    (by rw [n5]; exact Or.inl ⟨layout.node.IPI_PENDING, by simp [O2, layout.node.IPI_PENDING], rfl⟩)) h6\n',
             '    (by rw [n5]; exact Or.inl ⟨layout.node.IPI_PENDING, by simp [O2, layout.node.IPI_PENDING], rfl⟩)\n'
             '    (by rw [n5]; exact Or.inl ⟨layout.node.IPI_PENDING_HI, by simp [O2, layout.node.IPI_PENDING_HI], rfl⟩)) h6  -- a64\n'),
        ],
    },
}


HDR = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*'
                 r'(?:theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+(\S+)', re.M)


def drop_decls(text, names):
    paras = re.split(r'(\n\s*\n)', text)
    left = set(names)
    out = []
    for p in paras:
        decl = HDR.findall(p)
        hit = [n for n in decl if n in left]
        if hit:
            if len(decl) != 1:
                raise SystemExit('port_p2_a64: drop block declares %r, not only %r' % (decl, hit))
            left.discard(hit[0])
            p = '-- a64: dropped %s (AArch64 body differs)' % hit[0]
        out.append(p)
    if left:
        raise SystemExit('port_p2_a64: drop target not found: %r' % sorted(left))
    return ''.join(out)


def port_text(text, rules):
    if rules.get('drop'):
        text = drop_decls(text, rules['drop'])
    imports = rules.get('imports', {})
    subs = rules.get('subs', [])
    out = []
    table = dict(subs)
    pat = (r'(?<![\w.])(' + '|'.join(re.escape(x) for x, _ in subs) + r')(?![\w.])') if subs else None
    for line in text.splitlines(True):
        m = re.match(r'^import\s+(\S+)\s*$', line)
        if m and m.group(1) in imports:
            new = imports[m.group(1)]
            if new is None:
                continue
            line = 'import %s  -- a64: x86_64 %s\n' % (new, m.group(1).replace('Fl4Proofs.', '', 1))
            out.append(line)
            continue
        if pat and not m:
            hits = re.findall(pat, line)
            if hits:
                line = re.sub(pat, lambda mm: table[mm.group(1)], line)
                if '-/' not in line and not line.lstrip().startswith('/-'):
                    line = line.rstrip('\n') + '  -- a64: ' + ', '.join('%s->%s' % (h, table[h]) for h in hits) + '\n'
        out.append(line)
    t = ''.join(out)
    for old, new in rules.get('text', []):
        if old not in t:
            raise SystemExit('port_p2_a64: text rule not found: %r' % old)
        t = t.replace(old, new)
    t = re.sub(r'\bfl4_core\b(?!_a64)', 'fl4_core_a64', t)
    t = re.sub(r'\bFl4Core\.', 'Fl4CoreA64.', t)
    # `Fl4Proofs.P2.Serial` is the shared core-free model's namespace (`Fl4P2Base`): left alone.
    t = re.sub(r'\bFl4Proofs\.(?!P2\.Serial\b)', 'Fl4ProofsA64.', t)
    return t


def generate(root, mod):
    src = os.path.join(root, 'Fl4Proofs', 'P2', mod + '.lean')
    dst = os.path.join(root, 'Fl4ProofsA64', 'P2', mod + '.lean')
    with open(src, encoding='utf-8') as f:
        text = f.read()
    return dst, STAMP % mod + port_text(text, MODULES[mod])


def main():
    args = sys.argv[1:]
    check = '--check' in args
    args = [a for a in args if a != '--check']
    root = args[0] if args else 'proofs'
    bad = 0
    for mod in MODULES:
        dst, out = generate(root, mod)
        if check:
            cur = open(dst, encoding='utf-8').read() if os.path.exists(dst) else None
            if cur != out:
                print('port_p2_a64: %s is out of date' % dst)
                bad = 1
        else:
            with open(dst, 'w', encoding='utf-8') as f:
                f.write(out)
            print('wrote', dst)
    sys.exit(bad)


if __name__ == '__main__':
    main()
