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
            ('      (hfR htg (by simp) (by simp) (Or.inl (by simp))) eb\n',
             '      (hfR htg (by simp) (by simp) (Or.inl (by simp))) (hfR htg (by simp) (by simp) (Or.inl (by simp))) eb'
             '  -- a64: the VCPU link\n'),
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

# Line p2a64t (AArch64 local timer): the timer-interrupt local path, quiet and round-robin cases (x86_64
# `FootTimerIrq*`, `ProgGenTmLP`, `TmOnce`; the fire case stays the premises `hF` / `hFm`, as on x86_64). AArch64
# deltas: `irqn::MAX` = 5375 (x86_64 127) and `ks::NODES` = 223488 (x86_64 13568); `sched_quiet`'s
# `smp.none_pending` also reads `IPI_PENDING_HI`; `vcpu.check.guard_nvm` is P2-A64's (`P2/AccessVcpu.lean`);
# the four x86_64 P1 helpers are `P2/FootTimerIrqPre.lean`.
_IRQ_NUM = [('127', '5375'), ('13568', '223488')]
# `NEXT_IP` is `ELR_EL1` = register 32, TCB offset 512 (x86_64 368)
_IRQ_NX = [('368', '512')]
_IRQ_NXS = ('layout.reg.NEXT_IP]', 'layout.reg.NEXT_IP, layout.reg.ELR_EL1]')
_IRQ_SQ = ('      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n  have gtdue',
           '      (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
           '      ' + _IPI_HI_R + '  -- a64\n  have gtdue')
MODULES.update({
    'FootTimerIrqW': {'imports': {'Fl4Proofs.P1.LocalTimer': 'Fl4ProofsA64.P2.FootTimerIrqPre'}},
    'FootTimerIrqRe': {},
    'FootTimerIrqG': {},
    'FootTimerIrqF': {},
    'FootTimerIrqH': {},
    'FootTimerIrqQ': {},
    'FootTimerIrqQF': {'subs': _IRQ_NUM + _IRQ_NX, 'text': [_IRQ_NXS]},
    'FootTimerIrqAcc': {
        'subs': _IRQ_NUM + _IRQ_NX,
        'drop': ['vcpu.check.guard_nvm'],
        'text': [
            _IRQ_SQ, _IRQ_NXS,
            ('open Fl4Proofs.P2.PathObl (guard ScAcc rhA tmA RdHead NodeSt)',
             'open Fl4Proofs.P2.PathObl (guard ScAcc rhA tmA RdHead NodeSt vcpu.check.guard_nvm)'),
        ],
    },
})

# The round-robin case's walk (verbatim apart from `set_vm_root`'s read set, AArch64 `VmRootR`, in `Ch`, and the
# node offsets: `IPI_PENDING_HI` at 128 moves `L1_BITMAP` to 136, `L2_BITMAP` to 144 (x86_64 136) and
# `READY_QUEUES` to 176 (x86_64 168)).
_IRQ_L2 = [('136', '144')]
MODULES.update({
    'FootTimerIrqRR': {},
    'FootTimerIrqApp': {'subs': _IRQ_L2},
    'FootTimerIrqCh': {
        'subs': _IRQ_L2,
        'imports': {'Fl4Proofs.P2.AccessVm': 'Fl4ProofsA64.P2.AccessVmRoot'},
        'text': [('(hRV : PathObl.RdVm (L := L) R s t)', '(hRV : PathObl.VmRootR (L := L) R s t)  -- a64: RdVm')],
    },
    # P1's `append.foot` (AArch64): the queue / bitmap node words from 136 up, the extra word at 128
    'FootTimerIrqRT': {'subs': _IRQ_L2, 'text': [
        ('  · have h1 : 128 ≤ o.val := ho1\n', '  · have h1 : 136 ≤ o.val := ho1  -- a64: 128->136\n'),
        ('  · have h1 : o.val = 120 := ho1\n', '  · have h1 : o.val = 120 ∨ o.val = 128 := ho1  -- a64: IPI_PENDING_HI\n')]},
    'FootTimerIrqRM': {},
    'FootTimerIrqRW': {},
    'FootTimerIrqRF': {},
    'FootTimerIrqRC': {},
    'FootTimerIrqRS': {'text': [
        ('(Nat.le_of_eq (Eq.symm ho))))), h1, h2,\n',
         '(by rcases ho with h | h <;> omega)))), h1, h2,  -- a64: 120 or 128\n')]},
    'FootTimerIrqRB': {},
    'FootTimerIrqRD': {'text': [
        ('      exact nB _ (by rw [l1Off_val]) (by rw [l1Off_val]; omega) (by rw [l1Off_val])\n',
         '      exact nB _ (by rw [l1Off_val]; omega) (by rw [l1Off_val]; omega) (by rw [l1Off_val])  -- a64: L1 at 136\n')]},
    'FootTimerIrqRSt': {'subs': _IRQ_NUM},
})

# The round-robin case on the guarded store. AArch64's `set_vm_root` reads more than x86_64's `RdVm`
# (`VmRootR`): the bound-VCPU word, the `HIGH_VSPACE` slot, `STATE`, `RUN_VCPU`. `irq_accG_rr*` take two more
# premises: `hHv` (`R` holds the `HIGH_VSPACE` slot's two words, from `IrqLay.hv` [J]) and `hRv` (the current
# thread's `RUN_VCPU` is 0, `IrqLay.rv` [J]); `hRV3` is `irq_vmRootR` (`P2/FootTimerIrqVr.lean`).
_IRQ_HV = ('    (hAs : AsidOff (L := L) Ω Sg s)\n',
           '    (hAs : AsidOff (L := L) Ω Sg s)\n'
           '    (hHv : IrqOk st s → R (hvA (L.curW s)) ∧ R (core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64))  -- a64\n'
           '    (hRv : L.mem s (runVcpuA (L.curW s)) = 0#u64)  -- a64\n')
_IRQ_TAB = ('PathObl.RdTab (L := L) R s)', 'PathObl.TabRd (L := L) R s)')
MODULES.update({
    'FootTimerIrqRG': {
        'imports': {'Fl4Proofs.P2.FootTimerIrqRSt': 'Fl4ProofsA64.P2.FootTimerIrqVr'},
        'subs': _IRQ_NUM + _IRQ_NX + _IRQ_L2,
        'text': [
            _IRQ_SQ, _IRQ_NXS, _IRQ_TAB, _IRQ_HV,
            ('hKr hTab hAs ', 'hKr hTab hAs hHv hRv '),
            ('open Fl4Proofs.P2.PathObl (guard ScAcc rhA tmA RdHead NodeSt)',
             'open Fl4Proofs.P2.PathObl (guard ScAcc rhA tmA RdHead NodeSt AsidOff vcpu.check.guard_nvm)  -- a64: P2/VmPre.lean, P2/AccessVcpu.lean'),
            ('  have hRV3 : PathObl.RdVm (L := L) R s3 (L.curW s) := by\n'
             '    refine ⟨vtR.1, vtR.2, ?_, ?_⟩\n'
             '    · show R (core.num.U64.wrapping_add (L.ksb s3) _)\n'
             '      rw [k3]\n'
             '      exact hKr\'\n'
             '    · refine fun hi\' hhi => ?_\n'
             '      have aT := hAs hi\' hhi\n'
             '      rw [k3, kS s3 w13 _ aT.1 (fun hin => aT.2.1 ((hS.all _ hcs).2.2 _ (h0.omega _ aT.1).1 hin))]\n'
             '      exact hTab\' hi\' hhi\n',
             '  -- a64: `set_vm_root`\'s read set `VmRootR` (x86_64 `RdVm`), by `irq_vmRootR`\n'
             '  have hRV3 : PathObl.VmRootR (L := L) R s3 (L.curW s) := by\n'
             '    refine irq_vmRootR hT hcT hN hcC h0.omega\n'
             '      (hS.ksΩ _ (by simp [layout.ks.KERNEL_ROOT]) (by simp [layout.ks.KERNEL_ROOT])) hAs k3\n'
             '      (fun hi\' hhi => ?_) ?_ (cR 3664#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) vtR\n'
             '      (hHv hok) ?_ (cR 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) hKr\' hTab\'\n'
             '    · have aT := hAs hi\' hhi\n'
             '      exact kS s3 w13 _ aT.1 (fun hin => aT.2.1 ((hS.all _ hcs).2.2 _ (h0.omega _ aT.1).1 hin))\n'
             '    · rw [show runVcpuA (L.curW s) = core.num.U64.wrapping_add (L.curW s) 3672#u64 from rfl,\n'
             '        tc3 _ hcT 3672#u64 (by simp) (by simp) (by simp) (by simp) (by simp)]\n'
             '      exact hRv\n'
             '    · rw [stA_eq]; exact cR 3328#u64 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)\n'),
            ('Named premises: `hAs` [J] (P1 `AsidOff`: the ASID table and pool words are `Ω` words outside the SC frame `Sg`,\n'
             'as `AccessFastRR`\'s).\n-/',
             'Named premises: `hAs` [J] (P1 `AsidOff`: the ASID table and pool words are `Ω` words outside the SC frame `Sg`,\n'
             'as `AccessFastRR`\'s).\n\n'
             'AArch64 copy: `set_vm_root`\'s read set is `VmRootR` (`irq_vmRootR`, `P2/FootTimerIrqVr.lean`), which also\n'
             'holds the current thread\'s bound-VCPU word, `HIGH_VSPACE` slot, `STATE` and `RUN_VCPU`; `irq_accG_rr*` take\n'
             'two more premises: `hHv` [J] (the `HIGH_VSPACE` slot\'s words are readable, from `IrqLay.hv`) and `hRv` [J]\n'
             '(the current thread runs no VCPU, `RUN_VCPU = 0`, `IrqLay.rv`). `irqn::MAX` = 5375, `NEXT_IP` at 512;\n'
             '`sched_quiet` also reads `IPI_PENDING_HI`.\n-/'),
        ],
    },
})

# The case split, `irq_accG` and `PathObl.move` (`irq_move_acc` takes `hRv` [J], for the round-robin case's
# `set_vm_root`); `irqBody` is `P2/TimerProg.lean`'s; an accepted interrupt has `irq ≤ irqn::MAX = 5375`.
MODULES.update({
    'FootTimerIrqLP': {
        'subs': _IRQ_NUM,
        'drop': ['irqBody'],
        'text': [
            ('import Fl4Proofs.P2.FootTimerSetMv\n',
             'import Fl4Proofs.P2.FootTimerSetMv\nimport Fl4Proofs.P2.TimerProg  -- a64: `irqBody`\n'),
            _IRQ_TAB, _IRQ_HV,
            ('irq.val < 128 := by', 'irq.val < 5376 := by  -- a64: irqn::MAX = 5375'),
            ('hKr hTab hAs h\n', 'hKr hTab hAs hHv hRv h  -- a64\n'),
            ('    (hE : IrqEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac m s)\n    (hFm :',
             '    (hE : IrqEntK K st T Cs Ω H Sg Rp Scs Nt Z Ac m s)\n'
             '    (hRv : L.mem s (runVcpuA (L.curW s)) = 0#u64)  -- a64: the round-robin case\'s `set_vm_root`\n'
             '    (hFm :'),
            ('(fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) hE.asid h\n',
             '(fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩) hE.asid (fun _ => ⟨trivial, trivial⟩) hRv h  -- a64\n'),
            ('(`StLay`); `hF` / `hFm` (the fire case, p2j\'s line).\n-/',
             '(`StLay`); `hF` / `hFm` (the fire case, p2j\'s line).\n\n'
             'AArch64 copy: `irq_accG` passes `irq_accG_rr`\'s `hHv` / `hRv` (`P2/FootTimerIrqRG.lean`); `irq_move_acc`\n'
             'takes `hRv` [J] (the current thread\'s `RUN_VCPU` is 0, for the round-robin case\'s `set_vm_root`;\n'
             '`IrqLay.rv`); `irqBody` is `P2/TimerProg.lean`\'s; `irqn::MAX` = 5375.\n-/'),
        ],
    },
})

# Ownership of the timer interrupt's words. `IrqLay` (AArch64): the IRQ range is `irq < 5376`, the ASID table
# has 128 entries; two more [J] fields (Architect ruling 19:38Z): `hv`, the current thread's `HIGH_VSPACE` slot
# cap words lie in its own TCB slot (x86_64's `cs` covers offsets below 192 only), and `rv`, the current thread
# runs no VCPU (`RUN_VCPU = 0`). `irq_hv_rd` reads the `HIGH_VSPACE` words from `hv` (as `irq_rd_own`'s slot case).
MODULES.update({
    'FootTimerIrqOwn': {
        'text': [
            ('iq : irq.val < 128', 'iq : irq.val < 5376'),
            ('iqU : irq.val < 128', 'iqU : irq.val < 5376'),
            ('tab : ∀ hi : U64, hi.val < 2048', 'tab : ∀ hi : U64, hi.val < 128'),
            ('tabU : ∀ hi : U64, hi.val < 2048', 'tabU : ∀ hi : U64, hi.val < 128'),
            ('    TcbSlot K p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16\n',
             '    TcbSlot K p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16\n'
             '  /-- a64: the current thread\'s `HIGH_VSPACE` slot cap words (TCB offsets 192 / 200, the first 16 bytes of\n'
             '  its TCB slot 6; AArch64\'s `set_vm_root` reads them) lie in its own TCB slot [J]. -/\n'
             '  hv : ∀ k : U64, 192 ≤ k.val → k.val < 208 → ∃ p, region K (core.num.U64.wrapping_add (L.curW s) k) = .slot p ∧\n'
             '    TcbSlot K p ∧ (core.num.U64.wrapping_add (L.curW s) k).val - p.val < 16\n'
             '  /-- a64: the current thread runs no VCPU (`RUN_VCPU = 0`) [J]. -/\n'
             '  rv : L.mem s (runVcpuA (L.curW s)) = 0#u64\n'),
            ('/-- **`PathObl.acc` for the timer interrupt**',
             '/-- a64: **the current thread\'s `HIGH_VSPACE` slot words are readable** (`MaxR`, from `IrqLay.hv`, as\n'
             '`irq_rd_own`\'s slot case). -/\n'
             'theorem irq_hv_rd {irq : U64} {s : S} (hI : BXI st T Cs Ω H Sg Rp Scs Nt Z Ac s) (hL : StLay K st T Scs Z s)\n'
             '    (hY : IrqLay K st Nt irq s) {lk : S → U64 → Prop} :\n'
             '    MaxR K st lk s (hvA (L.curW s)) ∧ MaxR K st lk s (core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64) := by\n'
             '  have h0 := hI.1.choose_spec.choose_spec\n'
             '  have ht\' := h0.tcbs _ h0.curT\n'
             '  have one : ∀ k : U64, 192 ≤ k.val → k.val < 208 → k.val % 8 = 0 →\n'
             '      MaxR K st lk s (core.num.U64.wrapping_add (L.curW s) k) := by\n'
             '    intro k h1 h2 h8\n'
             '    obtain ⟨p, hr, hts, hlt⟩ := hY.hv k h1 h2\n'
             '    refine ⟨Or.inr ?_, field_aligned ht\' (by omega) h8, hL.nu (by rw [hr]; intro e; cases e)⟩\n'
             '    unfold GateOnly\n'
             '    simp only [own, hr, slotOwner]\n'
             '    rw [if_neg (by omega), if_pos hts]\n'
             '  have e8 : core.num.U64.wrapping_add (hvA (L.curW s)) 8#u64 = core.num.U64.wrapping_add (L.curW s) 200#u64 := by\n'
             '    rw [hvA_eq]; exact wadd_wadd ht\' (by simp) (by simp) (by simp)\n'
             '  rw [e8, hvA_eq]\n'
             '  exact ⟨one 192#u64 (by simp) (by simp) (by simp), one 200#u64 (by simp) (by simp) (by simp)⟩\n\n'
             '/-- **`PathObl.acc` for the timer interrupt**'),
            ('    hE.asid hF h\n', '    hE.asid (fun _ => irq_hv_rd hI hL hY) hY.rv hF h  -- a64\n'),
            ('`st_rd_own`\'s); `IrqEntK.lay` [J] / `asid` [J]; `hF` (the fire case, p2j\'s line).\n-/',
             '`st_rd_own`\'s); `IrqEntK.lay` [J] / `asid` [J]; `hF` (the fire case, p2j\'s line).\n\n'
             'AArch64 copy: `IrqLay` has the IRQ range `irq < 5376` and a 128-entry ASID table, and two more [J] fields:\n'
             '`hv` (the current thread\'s `HIGH_VSPACE` slot cap words, TCB offsets 192 / 200, lie in its own TCB slot;\n'
             'AArch64\'s `set_vm_root` reads them) and `rv` (the current thread runs no VCPU, `RUN_VCPU = 0`); `irq_hv_rd`\n'
             'reads the `HIGH_VSPACE` words from `hv`.\n-/'),
        ],
    },
})

# The declined runs and the fire-case reads (`may_run_here` also reads the bound-VCPU word, already in x86_64's
# read sets `MayRdC` / the `guardC` premises; `sched_quiet` also `IPI_PENDING_HI`; `READY_QUEUES` at 176), the
# obligation, `LocalPath` (`irq_move_acc` takes `IrqLay.rv`), the `IsProg` / `NoZero` discharge (`irq_isProg` /
# `irq_noZero` are `P2/TimerProg.lean`'s) and `ReadOnce`. `TmOnce`'s SlJ members (`irq_hroJ3`, `irq_pathsJ3G2*`,
# `irq_pathsKG2_startAt`, over x86_64's slot-lookup glue and P3's `SlJAt`) are left out: AArch64 has no P3.
_IRQ_MRH = ('PathObl.obj.Tcb.sc.guard t s h5, eq_of_spec_fd (obj.Tcb.sc.spec s t)]',
            'vcpu.bound.guardT s t h4, PathObl.obj.Tcb.sc.guard t s h5,  -- a64: the bound-VCPU word\n'
            '    eq_of_spec_fd (obj.Tcb.sc.spec s t)]')
_IRQ_DECDOC = ('AArch64 copy: `may_run_here` also reads the bound-VCPU word (in the read sets already), `sched_quiet` also\n'
               '`IPI_PENDING_HI`; `irqn::MAX` = 5375, `READY_QUEUES` at node offset 176.\n-/')
MODULES.update({
    'FootTimerIrqFC': {
        'subs': [('168', '176')],
        'text': [_IRQ_MRH,
                 ('`H`: `fun _ h => h` at the canonical instantiation `Nt = H.ntfns`).\n-/',
                  '`H`: `fun _ h => h` at the canonical instantiation `Nt = H.ntfns`).\n\n' + _IRQ_DECDOC)],
    },
    'FootTimerIrqDec': {
        'subs': _IRQ_NUM,
        'text': [
            _IRQ_MRH,
            ('    rD2 (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))]\n',
             '    rD2 (nR _ (by simp [layout.node.IPI_PENDING]) (by simp [layout.node.IPI_PENDING]))\n'
             '    ' + _IPI_HI_R + ']  -- a64\n'),
            ('`fun _ h => h` at the canonical instantiation `Nt = H.ntfns`).\n-/',
             '`fun _ h => h` at the canonical instantiation `Nt = H.ntfns`).\n\n' + _IRQ_DECDOC),
        ],
    },
    'FootTimerIrqObl': {
        'text': [
            ('irq_move_acc ar hA hK hUO hp hE.k (hFm', 'irq_move_acc ar hA hK hUO hp hE.k hE.ent.ly.rv (hFm'),
            ('  interp_guard interp_to_mguard StepOK)\n',
             '  interp_guard interp_to_mguard StepOK)\n'
             'open Fl4Proofs.P2.PathObl (AsidOff irqBody)  -- a64: P2/VmPre.lean, P2/TimerProg.lean\n'),
            ('at the canonical instantiation `Nt = H.ntfns`).\n-/',
             'at the canonical instantiation `Nt = H.ntfns`).\n\n'
             'AArch64 copy: `IrqLay` [J] also holds `hv` (the current thread\'s `HIGH_VSPACE` slot words) and `rv` (the\n'
             'current thread runs no VCPU), for the round-robin case\'s `set_vm_root` (`P2/FootTimerIrqOwn.lean`).\n-/'),
        ],
    },
    'ProgGenTmLP': {
        'imports': {'Fl4Proofs.P2.ProgGenTmTop': 'Fl4ProofsA64.P2.TimerProg'},
        'drop': ['irq_isProg', 'irq_noZero'],
    },
    'TmOnce': {
        'imports': {'Fl4Proofs.P2.ProgGenWire': 'Fl4ProofsA64.P2.ProgGenTmLP'},
        'drop': ['irq_hroJ3', 'irq_pathsJ3G2', 'irq_pathsJ3G2_startAt', 'irq_pathsKG2_startAt'],
        'text': [
            ('open Fl4Proofs.P2.PathObl (SlJAt IrqPreK irqPreK_of_chain)\n', ''),
            ('  stays the glue\'s (`SlJAt K σ` and the memory agreement at the start state).\n-/',
             '  stays the glue\'s (`SlJAt K σ` and the memory agreement at the start state).\n\n'
             'AArch64 copy: `irq_once_alt`, `irq_hro` and `irq_localPathG2` only; the SlJ members `irq_hroJ3`,\n'
             '`irq_pathsJ3G2`, `irq_pathsJ3G2_startAt`, `irq_pathsKG2_startAt` are left out (x86_64\'s slot-lookup glue and\n'
             'P3\'s `SlJAt`, which AArch64 lacks).\n-/'),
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


# --- A64-LR ---
# The x86_64 ReplyRecv fast-path P1 modules (`P1/FastRR`, `FastRRSum`, `FastRRSync`, `FastRRSame`), for the A64
# local-path refinements. `generate` resolves a key as a path under `Fl4Proofs/P2/` (source) and `Fl4ProofsA64/P2/`
# (output), so a `../P1/<Mod>` key reads `Fl4Proofs/P1/<Mod>.lean` and writes `Fl4ProofsA64/P1/<Mod>.lean`.
# AArch64 deltas: `reply_recv_found` / `reply_recv_vm_found` decline on `vcpu.bound s u != 0` before the bound-ntfn
# checks (`RRChecksG.vcpu`, one more walk step in `reply_recv_found_acc`); `handle_fault_reply`'s UnknownSyscall arm
# ends with `trap_extra_reply` (one more bind in `hfr_us`); the syscall entry writes `NEXT_IP - 4` to `FAULT_IP`.
# `RCaps` / `reply_caps_some` (A64 `P1/LocalSys.lean`) and `eq_bind_imp(')` / `eq_ite_imp` (A64
# `P1/LocalVcpuKeep.lean`) already exist with x86_64's statements and are dropped; `u64_sub0` is renamed
# `rr_u64_sub0` (line P2-A64T declares `Fl4ProofsA64.P1.u64_sub0`).
MODULES.update({
    '../P1/FastRR': {
        'imports': {'Fl4Proofs.P1.FastFaultEnt': 'Fl4ProofsA64.P1.LocalSys'},
        'drop': ['eq_bind_imp', "eq_bind_imp'", 'eq_ite_imp', 'RCaps', 'reply_caps_some'],
        'text': [
            ('`switch_to(u)`).\n',
             '`switch_to(u)`).\n\n'
             'AArch64 copy: the checks gain `vcpu.bound s u = 0` (`RRChecksG.vcpu`; `reply_recv_found` and\n'
             '`reply_recv_vm_found` decline on a receiver with a bound VCPU), `handle_fault_reply`\'s UnknownSyscall\n'
             'arm ends with `trap_extra_reply` (`hfr_us`); `RCaps` / `reply_caps_some` are `P1/LocalSys.lean`\'s and\n'
             '`eq_bind_imp` / `eq_bind_imp\'` / `eq_ite_imp` are `P1/LocalVcpuKeep.lean`\'s (same statements).\n'),
            ('  here : ∃ b, fastpath.schedulable_here st s u = ok b ∧ b = true\n',
             '  here : ∃ b, fastpath.schedulable_here st s u = ok b ∧ b = true\n'
             '  vcpu : ∃ i, vcpu.bound st s u = ok i ∧ ¬ (i != 0#u64) = true  -- a64: the bound-VCPU decline\n'),
            ('    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩\n',
             '    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩  -- a64: `vcpu`\n'),
            ('  obtain ⟨s2, -, h⟩ := bind_eq_ok h\n  have e := ok_inj_ff h\n',
             '  obtain ⟨s2, -, h⟩ := bind_eq_ok h\n'
             '  obtain ⟨s3, -, h⟩ := bind_eq_ok h  -- a64: `trap_extra_reply`\n'
             '  have e := ok_inj_ff h\n'),
        ],
    },
    '../P1/FastRRSum': {
        'text': [('u64_sub0', 'rr_u64_sub0')],
    },
    '../P1/FastRRSync': {},
    '../P1/FastRRSame': {
        'subs': [('2#u64', '4#u64')],
        'text': [
            ('* Top `kernel_entry.entry_of7r`',
             '* AArch64 copy: the syscall entry writes `NEXT_IP - 4` to `FAULT_IP` (`syscall_rr_general`,\n'
             '  `RRPreAtG`).\n'
             '* Top `kernel_entry.entry_of7r`'),
        ],
    },
})


# A64-LR gen 4: the chain `EntryInv` -> `RRPreAt5` / `RRPreAt2` -> `RRPreAtG` (x86_64 `P1/FastRREnt`, `FastRRFoot`,
# `FastRRLk`, `FastTailNvm`, `FastTailRR`), for the hand-written `RRPreAtG.of_inv` (A64 `P1/LocalRRVmInv.lean`).
# AArch64 deltas: the syscall entry writes `NEXT_IP - 4` to `FAULT_IP` (`2#u64` -> `4#u64`); `set_consumed`'s
# message registers are X0 / X2 / X1 (x86_64 RDI / R10 / RSI); `smp.send_pending.fp` takes the second pending word
# `IPI_PENDING_HI`. Declarations A64 already has with x86_64's statements are dropped: `regA`, `reg_ok`, `regA_val`,
# `regA_eq`, `rab_body_*2`, `rab_loop_congr2`, `rab_loop_slot`, `CapSW`, `CnOff` (`P1/LocalVcpuKeep.lean`),
# `TailPld` + accessors, `ne_of_valne` (`P1/TailPld.lean`). The helpers x86_64 takes from `P1/FastFaultInv` /
# `P1/FastFinInv` (fault-path modules) are the hand-written A64 `P1/RRFootBase.lean`; `here_facts` is A64
# `P2/AccessSched.lean`'s. `node_outside_sc` / `is_schedulable_congr` are renamed `rr_*` (line P2-A64T declares
# both in `Fl4ProofsA64.P1`).
_LR4_NOTE = ('\n\nAArch64 copy (A64-LR gen 4): the syscall entry writes `NEXT_IP - 4` to `FAULT_IP`; a declaration marked\n'
             '`-- a64: dropped` exists on AArch64 with the same statement (`P1/LocalVcpuKeep.lean`, `P1/TailPld.lean`).\n-/\n')
MODULES.update({
    '../P1/FastRREnt': {
        'subs': [('2#u64', '4#u64')],
        'text': [('\n-/\nimport ', _LR4_NOTE + 'import '), ('is_schedulable_congr', 'rr_is_schedulable_congr'),
                 ('import Fl4Proofs.P1.FastRRSame\n',
                  'import Fl4Proofs.P1.FastRRSame\n'
                  'import Fl4ProofsA64.P1.RRFootBase  -- a64: `rTcbA_val0`, `EntryHyps0` / `XG` (x86_64: via FastRR)\n'
                  'import Fl4ProofsA64.P2.AccessSched  -- a64: `is_null_ok`, `here_facts` (x86_64 P1.FastFaultInv)\n')],
    },
    '../P1/FastRRFoot': {
        'imports': {'Fl4Proofs.P1.FastFinInv': 'Fl4ProofsA64.P1.RRFootBase'},
        'drop': ['regA', 'reg_ok', 'regA_val', 'regA_eq'],
        'subs': [('2#u64', '4#u64'), ('13568', '223488')],  # 223488: AArch64 `ks::NODES` (kernel-global area)
        'text': [
            ('\n-/\nimport ', _LR4_NOTE + 'import '),
            ('node_outside_sc', 'rr_node_outside_sc'),
        ],
    },
    '../P1/FastRRLk': {
        'imports': {'Fl4Proofs.P1.RabCongr': 'Fl4ProofsA64.P1.LocalVcpuKeep'},
        'drop': ['rab_body_congr2', 'rab_body_cont2', 'rab_body_done2', 'rab_loop_congr2', 'rab_loop_slot',
                 'CapSW', 'CnOff'],
        'subs': [('2#u64', '4#u64')],
        'text': [('\n-/\nimport ', _LR4_NOTE + 'import ')],
    },
    '../P1/FastTailNvm': {
        'drop': ['ne_of_valne', 'TailPld', 'TailPld.ksb', 'TailPld.curAl', 'TailPld.tcbAl'],
        'text': [
            ('\n-/\nimport ', _LR4_NOTE + 'import '),
            ('import Fl4Proofs.P1.FastRRLk\n',
             'import Fl4Proofs.P1.FastRRLk\n'
             'import Fl4ProofsA64.P1.TailPld  -- a64: `TailPld` (x86_64: here)\n'
             'import Fl4ProofsA64.P1.QueueVsFin  -- a64: `vspace.set_vm_root.same`\n'),
            ('layout.reg.RDI', 'layout.reg.X0'), ('layout.reg.R10', 'layout.reg.X2'),
            ('layout.reg.RSI', 'layout.reg.X1'),
            ('(Or.inr ⟨layout.node.IPI_PENDING, by simp [layout.node.IPI_PENDING, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)) ?_',
             '(Or.inr ⟨layout.node.IPI_PENDING, by simp [layout.node.IPI_PENDING, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)\n'
             '    (Or.inr ⟨layout.node.IPI_PENDING_HI, by simp [layout.node.IPI_PENDING_HI, LowFree],\n'
             '      by rw [w5.2.1, nodeAt_of_ksb w5.1]⟩)) ?_  -- a64: IPI_PENDING_HI'),
        ],
    },
    '../P1/FastTailRR': {
        'imports': {'Fl4Proofs.P1.FastTailFault': 'Fl4ProofsA64.P1.FastTailNvm'},
        'subs': [('2#u64', '4#u64')],
        'text': [('\n-/\nimport ', _LR4_NOTE + 'import ')],
    },
})

# --- P2-A64S ---
# Integration of A64-LR with P2-A64T / P2-A64V: P2-A64T declares `Fl4ProofsA64.P1.sporadic.ready_of` (same statement,
# `P2/FootTimerIrqPre.lean`), so the generated `P1/FastRRSum` copy names its own `sporadic.ready_of_rr` (and its user
# `P1/FastRRFoot`).
MODULES['../P1/FastRRSum'].setdefault('text', []).append(('sporadic.ready_of', 'sporadic.ready_of_rr'))
MODULES['../P1/FastRRFoot'].setdefault('text', []).append(('sporadic.ready_of', 'sporadic.ready_of_rr'))
# --- end P2-A64S ---

if __name__ == '__main__':
    main()
