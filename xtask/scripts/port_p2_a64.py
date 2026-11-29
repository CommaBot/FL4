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
    # `RegionOK` / `UserOK` from P1's placement (AArch64 `ks::NODES` = 223488).
    'OwnLayout': {'subs': [('13568', '223488')]},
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

# Line p2a64t (AArch64 local timer): the `TCB_SetTimer` local path stack (x86_64 `FootTimer*`, `MoveTimer`,
# `PathAgree`, `StOnce`). Hand-written AArch64 modules sit between the generated ones where a lemma's AArch64
# body differs (`FootTimerMay`: `may_run_here`, which also checks for a bound VCPU).
MODULES.update({
    'FootTimer': {
        'imports': {'Fl4Proofs.P1.LocalTimer': 'Fl4ProofsA64.P1.LocalTimerSetRun'},
        'drop': ['may_run_here_true', 'set_timer_decline_walk', 'set_timer_decline_foot'],
        'text': [
            ('import Fl4ProofsA64.P1.LocalTimerSetRun  -- a64: x86_64 P1.LocalTimer\n',
             'import Fl4ProofsA64.P1.LocalTimerSetRun  -- a64: x86_64 P1.LocalTimer\n'
             'import Fl4ProofsA64.P2.AccessSched  -- a64: `aff_ok` (x86_64: via P1.LocalTimer)\n'),
            ('No named premises.\n-/',
             'No named premises.\n\n'
             'AArch64 copy: `may_run_here_true` is in `P2/FootTimerMay.lean` (AArch64\'s `may_run_here` also checks\n'
             'for a bound VCPU); the decline walk `set_timer_decline_walk` / `set_timer_decline_foot` is left out\n'
             '(x86_64\'s proof is the `decl_walk` loop; no module of the stack uses it).\n-/'),
        ],
    },
    'FootTimerTree': {'imports': {'Fl4Proofs.P2.FootTimer': 'Fl4ProofsA64.P2.FootTimerMay'}},
    'FootTimerIns': {},
    'FootTimerAcc': {},
    'FootTimerAccEq': {},
    'FootTimerAccStep': {},
    'FootTimerAccLoop': {},
    'FootTimerGE': {},
    'FootTimerGELoop': {},
    'FootTimerGERem': {},
    'FootTimerGEIns': {},
    'FootTimerFound': {},
    # `syscall.finish` after a local invocation. AArch64's `send_pending` also reads and clears `IPI_PENDING_HI`.
    'FootTimerFin': {
        'imports': {'Fl4Proofs.P2.AccessIo': 'Fl4ProofsA64.P2.AccessVcpu'},
        'text': [
            ('    have ipd := nd_at hNd k6.1 k6.2 _ ip ip8\n'
             '    exact smp.send_pending.guard ar s6 a4 ipd.1 ipd.2\n',
             '    have ipd := nd_at hNd k6.1 k6.2 _ ip ip8\n'
             '    have iph := nd_at hNd k6.1 k6.2 layout.node.IPI_PENDING_HI (by simp [layout.node.IPI_PENDING_HI])  -- a64\n'
             '      (by simp [layout.node.IPI_PENDING_HI])\n'
             '    exact smp.send_pending.guard ar s6 a4 ipd.1 iph.1 ipd.2 iph.2  -- a64\n'),
            # x86_64 `AccessIo`'s `state_ok'` (not in AArch64's `AccessVcpu`): P1's `obj.Tcb.state.spec`
            ("state_ok', hs]\n", "eq_of_spec_fd (obj.Tcb.state.spec (L := L) s t), hs]  -- a64: state_ok'\n"),
        ],
    },
    'PathAgree': {},
})

# AArch64 numbers and helpers shared by the `FootTimerSet*` copies: `FAULT_IP` is TCB offset 528 (x86_64 392),
# `SYSCALL_INSN_LEN` 4, `BADGE` / `MSG_INFO` are `X0` / `X1` and message registers 0 / 1 are `X2` / `X3`
# (x86_64 `RDI` / `RSI`, `R10` / `R8`); the prefix is line p2a64's `lvr_prefix` (x86_64 `lt_prefix`).
_ST_SUBS = [('392', '528'), ('layout.reg.RDI', 'layout.reg.X0'), ('layout.reg.RSI', 'layout.reg.X1'),
            ('layout.reg.R10', 'layout.reg.X2'), ('layout.reg.R8', 'layout.reg.X3')]
_ST_PREFIX = [
    ('wrapping_sub nx 2#u64', 'wrapping_sub nx 4#u64'),
    ('  obtain ⟨KF, hKF, hW⟩ := lt_prefix ar hT hN htT es1 eu hA\n',
     '  obtain ⟨-, hW, -⟩ := lvr_prefix ar hT hN et htT es1 eu hA  -- a64: x86_64 lt_prefix\n'
     '  have hKF : (528#u64 : U64).val = 528 := by simp  -- a64\n'),
    ('lt_tcbK hKF hT hN htT hW', 'lt_tcbK hT hN htT hW'),
]
MODULES.update({
    'FootTimerSet': {
        'imports': {'Fl4Proofs.P2.FootTimerIns': 'Fl4ProofsA64.P2.FootTimerPre'},
        'subs': _ST_SUBS,
        'text': _ST_PREFIX + [
            # AArch64's `set_timer_target_ok` also checks that `target` has no bound VCPU
            ('  refine ⟨ha, ?_⟩\n  rw [eq_of_spec_fd (obj.Tcb.timer_deadline.val (L := L) X g)] at h',
             '  refine ⟨ha, ?_⟩\n'
             '  obtain ⟨v, -, h⟩ := bind_eq_ok h  -- a64: the bound-VCPU check\n'
             '  by_cases cv : (v != 0#u64) = true\n'
             '  · rw [if_pos cv] at h; simp at h\n'
             '  rw [if_neg cv] at h\n'
             '  rw [eq_of_spec_fd (obj.Tcb.timer_deadline.val (L := L) X g)] at h'),
            # AArch64's `send_pending` also clears `IPI_PENDING_HI`
            ('  refine WP.spec_mono (smp.send_pending.fp hA s6 a4 (B := B) hN6 hBI) fun r hr => ?_\n',
             '  have hBI2 : B (L.nodeAt s6 (L.cpu s6) layout.node.IPI_PENDING_HI) := by  -- a64: IPI_PENDING_HI\n'
             '    rw [w6.2.1, nodeAt_of_ksb w6.1, eN5]\n'
             '    exact hBn _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI])\n'
             '      (by simp [layout.node.IPI_PENDING_HI])\n'
             '  refine WP.spec_mono (smp.send_pending.fp hA s6 a4 (B := B) hN6 hBI hBI2) fun r hr => ?_  -- a64\n'),
            ('No named premises.\n-/',
             'No named premises.\n\n'
             'AArch64 copy: `FAULT_IP` at TCB offset 528, `SYSCALL_INSN_LEN` 4, `BADGE` / `MSG_INFO` in `X0` / `X1`;\n'
             'the prefix is `lvr_prefix` (`P1/LocalVcpuKeep.lean`); `set_timer_target_ok` also checks for a bound\n'
             'VCPU; `send_pending` also clears `IPI_PENDING_HI`.\n-/'),
        ],
    },
})


# AArch64 reads two more words on the SetTimer path: the target's VCPU link (TCB offset 3664, a gate field) in
# `set_timer_target_ok`, and `IPI_PENDING_HI` (node offset 128) in `sched_quiet` (`smp.none_pending`).
# `set_timer_target_ok.guard` / `sched_quiet.guard` take them as one more read premise each (`h4`), and
# `StRd` holds the target's VCPU link beside its `AFFINITY` (one disjunct, so the other positions stay).
_TGT_VC = 'core.num.U64.wrapping_add target 3664#u64'
_IPI_HI_R = '(nR _ (by simp [layout.node.IPI_PENDING_HI]) (by simp [layout.node.IPI_PENDING_HI]))'
MODULES.update({
    'FootTimerSetG': {
        'text': [
            ('    PathObl.obj.Tcb.yield_to.guard t s h3, PathObl.obj.Tcb.sc.guard t s h5,\n',
             '    PathObl.obj.Tcb.yield_to.guard t s h3, vcpu.bound.guardT s t h4, PathObl.obj.Tcb.sc.guard t s h5,  -- a64\n'),
            ('    (h3 : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING)) :\n'
             '    localtimer.sched_quiet gS s (L.cpu s) = localtimer.sched_quiet st s (L.cpu s) := by\n'
             '  unfold localtimer.sched_quiet\n'
             '  rw [PathObl.sched.action.guard s h1, PathObl.sched.domain_time.guard s h2, PathObl.obj.node_get.guard s _ _ h3]\n',
             '    (h3 : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING))\n'
             '    (h4 : R (L.nodeAt s (L.cpu s) layout.node.IPI_PENDING_HI)) :  -- a64: `smp.none_pending`\n'
             '    localtimer.sched_quiet gS s (L.cpu s) = localtimer.sched_quiet st s (L.cpu s) := by\n'
             '  unfold localtimer.sched_quiet smp.none_pending  -- a64\n'
             '  rw [PathObl.sched.action.guard s h1, PathObl.sched.domain_time.guard s h2, PathObl.obj.node_get.guard s _ _ h3,\n'
             '    PathObl.obj.node_get.guard s _ _ h4]  -- a64\n'),
            ('    (h1 : R (affA target)) (h2 : R (tdA target)) (h3 : R (thA target))\n',
             '    (h1 : R (affA target)) (h2 : R (tdA target)) (h3 : R (thA target))\n'
             '    (h4 : R (core.num.U64.wrapping_add target 3664#u64))  -- a64: the target\'s VCPU link\n'),
            ('  rw [if_neg hi] at h ⊢\n  obtain ⟨d, ed, h⟩ := bind_eq_ok h\n',
             '  rw [if_neg hi] at h ⊢\n'
             '  rw [vcpu.bound.guardT s target h4]  -- a64: the bound-VCPU check\n'
             '  obtain ⟨v, ev, h⟩ := bind_eq_ok h\n'
             '  rw [ev]; simp only [bind_ok]\n'
             '  by_cases hv : (v != 0#u64) = true\n'
             '  · rw [if_pos hv] at h ⊢; exact h\n'
             '  rw [if_neg hv] at h ⊢\n'
             '  obtain ⟨d, ed, h⟩ := bind_eq_ok h\n'),
            ('  TW st s (L.cpu s) (StKeys st T s target) w ∨ CallerW (L.curW s) w ∨ w = affA target ∨\n',
             '  TW st s (L.cpu s) (StKeys st T s target) w ∨ CallerW (L.curW s) w ∨\n'
             '    (w = affA target ∨ w = core.num.U64.wrapping_add target 3664#u64) ∨  -- a64: + the target\'s VCPU link\n'),
            ('No named premises.\n-/',
             'No named premises.\n\n'
             'AArch64 copy: `may_run_here` and `set_timer_target_ok` also read a VCPU link (TCB offset 3664),\n'
             '`sched_quiet` also `IPI_PENDING_HI`; their guard lemmas take those words, and `StRd` holds the\n'
             'target\'s VCPU link.\n-/'),
        ],
    },
    'FootTimerSetR': {},
    'FootTimerSetRe': {},
    # `Serial.ClsOwner` resolves through x86_64's namespace `Fl4Proofs.P2`; spelled out on AArch64
    'MoveTimer': {'text': [('{ko : U64 → Serial.ClsOwner U64}', '{ko : U64 → Fl4Proofs.P2.Serial.ClsOwner U64}')]},
    'FootTimerSetAcc': {
        'subs': _ST_SUBS,
        'text': _ST_PREFIX + [
            ('    sched_quiet.guard s (nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) hD2\n'
             '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n',
             '    sched_quiet.guard s (nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) hD2\n'
             '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
             '      ' + _IPI_HI_R + '  -- a64\n'),
            ('      (gRd _ (field_aligned (hT _ htg) (by simp) (by simp)) (Or.inr (Or.inr (Or.inl rfl))))\n'
             '      (keyR _ tgK _ (by simp) (by simp) (by simp)).1 (keyR _ tgK _ (by simp) (by simp) (by simp)).1 eb\n',
             '      (gRd _ (field_aligned (hT _ htg) (by simp) (by simp)) (Or.inr (Or.inr (Or.inl (Or.inl rfl)))))  -- a64\n'
             '      (keyR _ tgK _ (by simp) (by simp) (by simp)).1 (keyR _ tgK _ (by simp) (by simp) (by simp)).1\n'
             '      (gRd _ (field_aligned (hT _ htg) (by simp) (by simp)) (Or.inr (Or.inr (Or.inl (Or.inr rfl))))) eb  -- a64\n'),
        ],
    },
    'FootTimerSetOwn': {
        'text': [
            ('  rcases h with h | ⟨k, h1, h2, -, h4, rfl⟩ | rfl | rfl | rfl | h | ⟨hne, rfl | h⟩\n'
             '  · exact Or.inl (held_core (tw_own hL hT ho h))\n',
             '  rcases h with h | ⟨k, h1, h2, -, h4, rfl⟩ | (rfl | rfl) | rfl | rfl | h | ⟨hne, rfl | h⟩  -- a64\n'
             '  · exact Or.inl (held_core (tw_own hL hT ho h))\n'),
            ('  · exact gate htg (by simp) (by simp) (Or.inl (by simp))\n',
             '  · exact gate htg (by simp) (by simp) (Or.inl (by simp))\n'
             '  · exact gate htg (by simp) (by simp) (by simp [GateField])  -- a64: the target\'s VCPU link\n'),
            ('  rcases h with h | ⟨k, h1, h2, -, h4, rfl⟩ | rfl | rfl | rfl | h | ⟨hne, rfl | h⟩\n'
             '  · exact hL.nu_own (m := L.mem s) (by rw [tw_own hL hT ho h]; intro e; cases e)\n'
             '  · exact hL.nu_tcb h0.curT h1 h2\n'
             '  · exact hL.nu_tcb htg (by simp) (by simp)\n',
             '  rcases h with h | ⟨k, h1, h2, -, h4, rfl⟩ | (rfl | rfl) | rfl | rfl | h | ⟨hne, rfl | h⟩  -- a64\n'
             '  · exact hL.nu_own (m := L.mem s) (by rw [tw_own hL hT ho h]; intro e; cases e)\n'
             '  · exact hL.nu_tcb h0.curT h1 h2\n'
             '  · exact hL.nu_tcb htg (by simp) (by simp)\n'
             '  · exact hL.nu_tcb htg (by simp) (by simp)  -- a64: the target\'s VCPU link\n'),
        ],
    },
})

_SQ_OLD = ('(nR _ (by simp [layout.node.SCHED_ACTION]) (by simp [layout.node.SCHED_ACTION])) rD2\n'
           '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]\n')
MODULES.update({
    'FootTimerSetDec': {
        'imports': {'Fl4Proofs.P2.FootTimerSetOwn': 'Fl4ProofsA64.P2.FootTimerDecPre'},
        'subs': _ST_SUBS,
        'text': _ST_PREFIX + [
            (_SQ_OLD, _SQ_OLD[:-2] + '\n      ' + _IPI_HI_R + ']  -- a64\n'),
            ('        rAt (tgR _ (by simp) (by simp) (by simp)) (tgR _ (by simp) (by simp) (by simp)) eb\n',
             '        rAt (tgR _ (by simp) (by simp) (by simp)) (tgR _ (by simp) (by simp) (by simp))\n'
             '        (gateR htg (by simp) (by simp) (by simp) (by simp [GateField])) eb  -- a64: the VCPU link\n'),
        ],
    },
    'FootTimerSetFar': {
        'text': [
            ('    split at e\n    · simp at e\n    obtain ⟨d, ed, e⟩ := bind_eq_ok e\n',
             '    split at e\n    · simp at e\n'
             '    obtain ⟨v, -, e⟩ := bind_eq_ok e  -- a64: the bound-VCPU check\n'
             '    split at e\n    · simp at e\n'
             '    obtain ⟨d, ed, e⟩ := bind_eq_ok e\n'),
            ('      (fA htg (by simp) (by simp)) eb\n',
             '      (fA htg (by simp) (by simp)) (fA htg (by simp) (by simp)) eb  -- a64: the VCPU link\n'),
        ],
    },
})

# The obligation, `LocalPath` and `move` of the SetTimer path (AArch64: `FAULT_IP` at 528).
MODULES.update({
    'FootTimerSetObl': {'subs': [('392', '528')]},
    'FootTimerSetLP': {},
    'FootTimerSetMv': {},
})

# `ReadOnce` of the SetTimer tree. `OnceWalk` (x86_64 line hpzg's walking steps) reads AArch64's trees
# (`ProgGenTmTop` holds `R.obj.Slot.cap`); `ProgGenStLP`'s `st_isProg` / `st_noZero` are `P2/SetTimerProg.lean`'s;
# `IoOnce`'s `once_ite0` is `P2/OnceIte.lean` (with `OnceWithin`'s `bind_shape`); x86_64 reaches `set_timer_localPathM`
# through `ProgGenWire`, AArch64 imports `FootTimerSetMv`. `StOnce`'s walk takes AArch64's bound-VCPU check of
# `set_timer_target_ok` (the target's VCPU link, a gate field, is in `MaxR`); its SlJ top-level member
# (`tm_pathsKG2`, over x86_64's slot-lookup glue `SlJStLocTop`, which AArch64 lacks) is left out.
MODULES.update({
    'OnceWalk': {'imports': {'Fl4Proofs.P2.ProgGenL2': 'Fl4ProofsA64.P2.ProgGenTmTop'}},
    'ProgGenStLP': {
        'imports': {'Fl4Proofs.P2.ProgGenLTop': 'Fl4ProofsA64.P2.SetTimerProg'},
        'drop': ['st_isProg', 'st_noZero'],
    },
    'StOnce': {
        'imports': {'Fl4Proofs.P2.ProgGenWire': 'Fl4ProofsA64.P2.FootTimerSetMv',
                    'Fl4Proofs.P2.IoOnce': 'Fl4ProofsA64.P2.OnceIte'},
        'drop': ['tm_pathsKG2', 'tm_pathsKG2_startAt'],
        'text': [
            ('open Fl4Proofs.P2.PathObl (StEntKK lpRestrict SlJAt tm_pathsK)\n', ''),
            ('  have keyR : ∀ y ∈ W0.keys, ∀ k : U64, 3528 ≤ k.val → k.val < 3576 → k.val % 8 = 0 →\n',
             '  have rVc : R\' (core.num.U64.wrapping_add target 3664#u64) := ⟨Or.inr (by  -- a64: the VCPU link\n'
             '      have e := hL.own_tcb hT (L.mem s) hE.tg (k := 3664#u64) (by simp) (by simp)\n'
             '      unfold fld at e\n'
             '      unfold GateOnly; rw [e, tcbOwner, if_pos (show GateField (3664#u64).val by simp [GateField])]),\n'
             '    field_aligned (hT _ hE.tg) (by simp) (by simp), nuT hE.tg (by simp) (by simp)⟩\n'
             '  have keyR : ∀ y ∈ W0.keys, ∀ k : U64, 3528 ≤ k.val → k.val < 3576 → k.val % 8 = 0 →\n'),
            ('  -- the deadline: the one racy read\n',
             '  -- a64: the bound-VCPU check\n'
             '  refine once_gstep hR0 hW0 (R.vcpu.bound_nz _) h (fun r h1 => ?_) (fun r h1 hk1 Wd5\' _ => ?_)\n'
             '  · rw [R.vcpu.bound_eq] at h1 ⊢\n'
             '    rw [vcpu.bound.guardT (gS := guard st R\' R\') s\' target rVc]\n'
             '    exact h1\n'
             '  replace h := hk1\n'
             '  rw [R.vcpu.bound_eq] at h1\n'
             '  obtain ⟨i2, -, rfl⟩ := bind_shape h1\n'
             '  dsimp only at h ⊢\n'
             '  refine once_ite h (fun _ _ => by simp only [SProg.sbind, Bool.false_eq_true, ↓reduceIte, Once]) (fun _ h => ?_)\n'
             '  try simp only [SProg.sbind_assoc, SProg.sbind] at h ⊢\n'
             '  -- the deadline: the one racy read\n'),
            ('`SlJAtZ.stLay`). Premises otherwise `set_timer_localPathG`\'s minus `hro`.\n-/',
             '`SlJAtZ.stLay`). Premises otherwise `set_timer_localPathG`\'s minus `hro`.\n\n'
             'AArch64 copy: the walk also passes `set_timer_target_ok`\'s bound-VCPU check (the target\'s VCPU link,\n'
             'a gate field, is in `MaxR`); `tm_pathsKG2` / `tm_pathsKG2_startAt` are left out (x86_64\'s slot-lookup\n'
             'glue `SlJStLocTop` has no AArch64 counterpart yet).\n-/'),
        ],
    },
})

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
