# X64 MCS Isabelle reference overlay provenance

Base is `seL4/l4v@f44de69e426184f5edff14aeb8d8e03385f33c01`. C references use `seL4/seL4@c98d70adf15e8be7d3b99085c28d057069ba7155`. Line numbers in donor columns refer to those pinned revisions. The first column uses zero-context hunk line numbers on the patched side. The distributed patch includes normal unified context. The overlay is independently specified using these upstream inputs.

| Path and patched lines | Pinned provenance | Adaptation |
| --- | --- | --- |
| `spec/abstract/X64/Arch_A.thy:15` | l4v `spec/abstract/RISCV64/Arch_A.thy:10–12` | Use the MCS import ancestor that provides capability helpers. |
| `spec/abstract/X64/ArchIpcCancel_A.thy:14` | l4v `spec/abstract/RISCV64/ArchIpcCancel_A.thy:9–11`, `spec/abstract/AARCH64/ArchIpcCancel_A.thy:10–12`, `spec/abstract/Sporadic_A.thy:10–12,111–116`, and `spec/abstract/IpcCancel_A.thy:403–413,507–514` | Import the MCS theory that provides the refill check used by the generic IPC cancellation theory. |
| `spec/abstract/X64/Arch_Structs_A.thy:181–186` | l4v `spec/abstract/RISCV64/Arch_Structs_A.thy:123–127` | Use the donor's no-badge architecture capability default and simplification lemma. |
| `spec/abstract/X64/Arch_Structs_A.thy:196–199` | l4v `spec/abstract/RISCV64/Arch_Structs_A.thy:145–147`, seL4 `libsel4/sel4_arch_include/x86_64/sel4/sel4_arch/constants.h:32–34` | Add the five-bit reply object size bound in the MCS profile. |
| `spec/abstract/X64/Arch_Structs_A.thy:461–468` | l4v `spec/abstract/RISCV64/Arch_Structs_A.thy:314–320` | Copy the 64-bit timing argument and result word conversions. |
| `spec/abstract/X64/Init_A.thy:86` (two deletions) | l4v `spec/abstract/RISCV64/Init_A.thy:108–126`, seL4 `include/object/structures.h:179–203` | Replace the legacy reply and caller slots with the MCS layout used below. |
| `spec/abstract/X64/Init_A.thy:88–89` | l4v `spec/abstract/RISCV64/Init_A.thy:113–115` | Initialize MCS fault-handler and timeout-handler caps in the donor's field order, before the thread state. |
| `spec/abstract/X64/Init_A.thy:90` (one deletion) | l4v `spec/abstract/RISCV64/Init_A.thy:113–115` | Replaced the pre-MCS fault-handler field with the preceding MCS record fields. |
| `spec/abstract/X64/Init_A.thy:95–96` | l4v `spec/abstract/RISCV64/Init_A.thy:119–122` | Initialize the idle TCB scheduling context and yield link. |
| `spec/abstract/X64/Init_A.thy:97` (one deletion) | l4v `spec/abstract/RISCV64/Init_A.thy:108–126`, seL4 `include/object/structures.h:271–280` MCS TCB layout | Remove the legacy timeslice field from the MCS record literal. |
| `spec/abstract/X64/Init_A.thy:102–107` | l4v `spec/abstract/RISCV64/Init_A.thy:127–132` | Add the donor's independently initialized idle scheduling-context object to the existing X64 heap. |
| `spec/abstract/X64/Init_A.thy:128–131` | l4v `spec/abstract/RISCV64/Init_A.thy:153–157` | Install the missing MCS initial state fields with the donor values. |
| `spec/abstract/X64/Init_A.thy:139` | l4v `spec/abstract/RISCV64/Init_A.thy:164–166` | Initialize an empty MCS release queue. |
| `spec/abstract/X64/Machine_A.thy:135–137` | l4v `spec/abstract/RISCV64/Machine_A.thy:137–147`, l4v `spec/abstract/X64/Init_A.thy:25–43`, seL4 `src/model/statedata.c:101` | Apply the donor's aligned dummy SC placement to the existing X64 layout. The first free page boundary after the last initial page table at offset `0x6000` is `0x7000`. The C object uses alignment rather than a fixed architectural address. |
| `spec/abstract/X64/Machine_A.thy:140` | l4v `spec/abstract/RISCV64/Machine_A.thy:195` | Requalify the MCS idle scheduling-context pointer for shared theories. |
| `spec/design/m-skel/X64/MachineTypes.thy:39–49` | seL4 `include/arch/x86/arch/64/mode/machine/registerset.h:36–42,68–69,117–138` and `libsel4/sel4_arch_include/x86_64/sel4/sel4_arch/constants.h:130–152`; l4v `spec/haskell/src/SEL4/Machine/RegisterSet/X64.lhs:23–53` | Map reply and NBSend destination to R12 and R13. Use the 19 C timeout reply registers in enum order, resolving the TLS alias to FS_BASE. |
| `spec/design/m-skel/X64/MachineTypes.thy:66–67` | l4v `spec/design/m-skel/RISCV64/MachineTypes.thy:55–56` | Include donor MCS time state fields. |
| `spec/design/m-skel/X64/MachineTypes.thy:75–78` | l4v `spec/design/m-skel/RISCV64/MachineTypes.thy:66–68` | Include the donor's underspecified time oracle. |
| `spec/design/m-skel/X64/MachineTypes.thy:105–106` | l4v `spec/design/m-skel/RISCV64/MachineTypes.thy:93–97` | Initialize the two donor fields to zero. |
| `spec/design/skel/X64/Arch_Structs_B.thy:21–23` | seL4 `include/arch/x86/arch/machine/timer.h:36–39`; l4v `spec/design/skel/RISCV64/Arch_Structs_B.thy:18–23` and `spec/haskell/src/SEL4/Machine/Hardware/RISCV64.hs:336–337` | Implement the X64 C one-microsecond precision using the pinned Time theory. |
| `spec/design/skel/X64/Arch_Structs_B.thy:26–28` | l4v `spec/design/skel/RISCV64/Arch_Structs_B.thy:25–28` | Publish the required design-spec constant to the shared scheduler. |
| `spec/machine/X64/MachineOps.thy:14` | l4v `spec/machine/RISCV64/MachineOps.thy:9–15` | Import the pinned Time theory. |
| `spec/machine/X64/MachineOps.thy:107–132` | l4v `spec/machine/RISCV64/MachineOps.thy:78–103`; seL4 `include/arch/x86/arch/machine/timer.h:45–48,63–73` | Use the donor's bounded monotonic time and its machine-rest interface for deadline setting. |
| `spec/machine/X64/MachineOps.thy:174–176` | seL4 `include/arch/x86/arch/machine/timer.h:41–43`; l4v `spec/machine/RISCV64/MachineOps.thy:160–161` | Supply the required timing hook with the X64 C no-op semantics. |
| `spec/machine/X64/Platform.thy:62–64` | seL4 `include/plat/pc99/plat/machine.h:16,34–40,56–61`, `configs/X64_verified.cmake:15`; l4v `spec/machine/RISCV64/Platform.thy:172–173` | Expose the PC99 one-core timer IRQ, `157-0x20=125`, equal to the existing `maxIRQ`. |

The scope is the architecture compilation gap. Existing X64 choices that still compile, including the five-bit notification object size, IPC buffer lookup slot, and VMFault label, stay at their pinned values. All generic .thy sources remain byte-identical to the pin. The generated config uses the separately recorded build-only CMake override. Direct X64 generation uses the pinned translator, its X64 preprocessor flags and input templates.
