/-
P3 (aarch64, A64-P3 Lift 1b, part C3): **`derive_roots` against the spec's CSpace / VSpace root decode**: re-export of
`Stage3DecErrTcbRootsCoreA` (the lemmas moved there) with the decode-error chain's buffer module, as the importers of the
old module expect.
-/
import Fl4ProofsA64.P3.Stage3DecErrTcbRootsCoreA
import Fl4ProofsA64.P3.Stage3DecErrTcbBufA
