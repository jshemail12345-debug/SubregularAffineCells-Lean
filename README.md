# SubregularAffineCells-Lean

Lean 4 verification accompanying the paper

**Sihai Jin, “Subregular Affine Cells and the Level -1 Vertex Algebra of Type D”**

The original paper is available as arXiv:2608.11997.

## Overview

This repository contains the Lean 4 formalization accompanying the verification report for the paper above.

The formalization kernel-checks substantial parts of the internal proof architecture, including:

* arithmetic and type-D lattice arguments;
* the zero-orbit rigidity argument;
* the type-D norm gap;
* numerical node-weight calculations;
* reconstruction of the exhaustion theorem;
* the logical assembly of the Section 4 membership argument;
* classification of the candidate quotient;
* the passage to the simple quotient;
* the additive Grothendieck-group / affine left-cell identification.

Advanced representation-theoretic results for which foundational infrastructure is not developed here—including VOA theory, BRST/Drinfeld–Sokolov reduction, finite W-algebras, Skryabin equivalence, primitive-ideal theory, and affine Hecke-theoretic realization—are isolated as explicit semantic interfaces.

The repository therefore does **not** claim a foundational formalization of the entire paper starting from the definitions of vertex algebras.

## Main Lean file

The principal source file is

`SubregularAffineCells.lean`

The final theorem is

`DTypeMainTheorem.theorem_1_1`.

## Verified environment

The source was successfully checked with:

* Lean: `4.34.0-rc1`
* Lean commit: `3447a668783dbce1a8fdb97101dd067687b2b418`
* Mathlib: `v4.34.0-rc1`
* Mathlib commit: `de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11`

The compilation completed with exit code `0`.

Running

```lean
#print axioms DTypeMainTheorem.theorem_1_1
```

gave

```text
[propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, or user-declared mathematical `axiom` occurs in the released source.

## Reproducing the verification

Clone or download this repository and enter the project directory.

Fetch the Mathlib cache:

```bash
lake exe cache get
```

Then check the formalization:

```bash
lake env lean SubregularAffineCells.lean
```

A successful run exits with code `0`.

The exact dependency versions are frozen by:

* `lean-toolchain`
* `lakefile.toml`
* `lake-manifest.json`

## Formalization boundary

Detailed audits of the formalization boundary are included in:

* `SECTION4_BOUNDARY_AUDIT.txt`
* `SECTION5_BOUNDARY_AUDIT.txt`
* `SECTION6_BOUNDARY_AUDIT.txt`

A summary of the actual kernel verification is recorded in:

* `VERIFICATION.txt`

The guiding distinction is between:

1. explicit representation-theoretic semantic inputs;
2. coordinate and arithmetic computations checked internally by Lean;
3. deductions and theorem assembly checked by the Lean kernel.

## Verification report

A separate verification report describes the formalization architecture, the trusted mathematical boundary, and the correspondence between results in the paper and declarations in the Lean source.

The arXiv link to the verification report will be added here after submission.

## Acknowledgements

The author acknowledges the assistance of the language model **DeepSeek-V4-Pro** in drafting and refining portions of the Lean 4 formalization and in preparing the verification report.

The author is responsible for the mathematical statements, the formalization boundary, the verification claims, and the final contents of the released source and report.

## Author

**Sihai Jin**

Department of Mathematics, Sichuan University
