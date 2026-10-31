# Local Lean environment

The following installation and checks were completed on 31 October 2026
on the user's Windows laptop.

| Component | Verified value |
|---|---|
| Lean | 4.33.0, Release, `x86_64-w64-windows-gnu` |
| Lean revision | `d8b18978322de05a8f3dba51ef03cf5461676c17` |
| Lake | `5.0.0-src+d8b1897`, using Lean 4.33.0 |
| Default toolchain | `leanprover/lean4:v4.33.0` |
| ABPTV toolchain | The same version, selected by `lean/lean-toolchain` |
| Mathlib revision | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| Dependencies | All nine source checkouts match the existing manifest revisions |
| Precompiled files | 8,690 downloaded and extracted successfully |

## Installation

The official Windows archive was obtained from the
[Lean 4.33.0 release](https://github.com/leanprover/lean4/releases/tag/v4.33.0).
The downloaded `lean-4.33.0-windows.tar.zst` had the published size of
583,425,362 bytes and matched the SHA-256 digest supplied by the
[official release metadata](https://api.github.com/repos/leanprover/lean4/releases/tags/v4.33.0):

```text
60d045a2ef45fca55a620b7d55be682e8439ec8d1fc9a8bcd2615da7dffba26a
```

Elan's embedded downloader stalled. The same official archive was
therefore obtained with Windows curl and verified before extraction.
The permanent extracted installation is at
`C:\Users\kayue\.elan\manual-toolchains\lean-4.33.0-windows`.
It was registered using `elan toolchain link` under the prescribed name,
then selected using `elan default leanprover/lean4:v4.33.0`.
The installation does not depend on the temporary download directory.

The project's existing toolchain specification, Lake configuration, and
dependency manifest were retained. The pinned source checkouts were
prepared independently of the earlier local Langlands checkout.

## Library preparation

From the project's `lean` directory, `lake exe cache get` completed
successfully and extracted all 8,690 files. The working download used a
temporary, process-specific curl configuration with eight simultaneous
connections and explicit connection and transfer timeouts.

## Checks completed

The default `lean --version` and the project's `lake env lean --version`
both reported Lean 4.33.0. A direct compiler check recognized `Nat` and
evaluated a natural-number expression successfully.

The following input was then checked successfully by
`lake env lean --stdin` in the project's `lean` directory:

```lean
import Mathlib
#check LinearMap.IsPositive
#check RootPairing.weylGroup
#check Representation.IntertwiningMap
#check LinearMap.IsPosSemidef
```

The command returned successfully and printed the types of all four
declarations. This establishes that the prescribed compiler can load the
prepared mathlib library and these relevant foundations.

All 24 ABPTV mathematical entries remain drafts. This installation and
library check do not constitute a proof of an ABPTV theorem or a complete
build of the inherited Langlands declarations. Compatibility of Jiajun Ma's
covering-group declarations with this prescribed version remains a
separate formalization task.

Subsequent verification on 2026-10-31: the unchanged double-cover module
and the commutator-pairing lemma have now been checked with Lean 4.33.
See the [lemma verification record](abptv-commutator-pairing-verification.md)
for the resulting statements, dependency revisions, and axiom audit.
