---
id: root_data.crystallographic_and_reduced
title: Crystallographic and Reduced Root Systems
kind: definition
status: formalized
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
uses:
- root_data.root_pairing
lean:
  repository: mathlib
  modules:
  - Mathlib.LinearAlgebra.RootSystem.IsValuedIn
  - Mathlib.LinearAlgebra.RootSystem.Reduced
  declarations:
  - RootPairing.IsCrystallographic
  - RootPairing.IsReduced
verification:
  definition: accepted
  proof: not_applicable
  alignment: aligned
---

# Crystallographic and Reduced Root Systems

Two integrality/finiteness conditions on root pairings play a central role in the
structure theory of algebraic groups: **crystallographicity** (integrality of Cartan
integers) and **reducedness** (no root is a non-trivial scalar multiple of another).

## Crystallographic root systems

**Definition.** A root pairing `RootPairing ι R M N` is **crystallographic** if for
all indices `i, j : ι`,

$$
  \langle \mathrm{root}(i),\thinspace \mathrm{coroot}(j) \rangle \thickspace\in\thickspace \mathbb{Z}.
$$

Equivalently, the image of the pairing `⟨root –, coroot –⟩` lies in the subring
$`\mathbb{Z} \hookrightarrow R`$. In Mathlib this is captured by the typeclass
`IsCrystallographic`, which asserts `IsValuedIn ℤ` for the root–coroot pairings.

**Geometric meaning.** Crystallographicity is the integrality condition that makes a
root system compatible with a lattice (the **root lattice** $`\mathbb{Z}\Phi \subseteq M`$). It is automatically satisfied for root data (which live over $`\mathbb{Z}`$) and
for any root system arising from an algebraic group over $`\mathbb{Z}`$. Real root
systems that are not crystallographic (e.g.\ rank-2 systems with angles $`\pi/5`$)
do not correspond to algebraic groups.

**Examples of crystallographic root systems:** all of $`A_n`$, $`B_n`$, $`C_n`$,
$`D_n`$, $`E_6`$, $`E_7`$, $`E_8`$, $`F_4`$, $`G_2`$ are crystallographic.

## Reduced root systems

**Definition.** A root pairing is **reduced** if no root is a non-trivial scalar
multiple of another root. Precisely: if `i, j : ι` satisfy $`\mathrm{root}(j) = c \cdot \mathrm{root}(i)`$ for some $`c \in R`$, then $`c = \pm 1`$ (and `j` is either `i`
or the index of $`-\mathrm{root}(i)`$). Mathlib: `RootPairing.IsReduced`.

**Linear dependence and Coxeter weights.** For a finite crystallographic root pairing
over a field of characteristic zero, two roots are linearly independent
in $`M`$ if and only if their Coxeter weight satisfies

$$
  \mathrm{coxeterWeight}(i, j) \ne 4.
$$

This is `RootPairing.linearIndependent_iff_coxeterWeightIn_ne_four`.
Coxeter weight four means that the roots are proportional. It occurs also
when the roots are equal or opposite in a reduced root system; it is not
a criterion for nonreducedness.

## Admissible Coxeter weights

For a finite crystallographic root pairing over a field of characteristic zero, the Coxeter weight
$`\langle \alpha, \beta^\vee \rangle \cdot \langle \beta, \alpha^\vee \rangle`$
must lie in $`\lbrace0, 1, 2, 3, 4\rbrace`$. The Cartan integer pairs
$`(\langle \alpha, \beta^\vee \rangle,\thinspace \langle \beta, \alpha^\vee \rangle)`$ are
further constrained; the admissible pairs (up to interchange) are:

| Coxeter weight | Cartan integer pairs | Interpretation |
|---|---|---|
| 0 | $`(0, 0)`$ | Orthogonal roots |
| 1 | $`(1, 1)`$ or $`(-1, -1)`$ | Equal lengths; angle $`\pi/3`$ or $`2\pi/3`$ |
| 2 | $`(1, 2)`$ or $`(-1, -2)`$ | Squared lengths have ratio two |
| 3 | $`(1, 3)`$ or $`(-1, -3)`$ | Triple bond (G₂) |
| 4 | $`(2,2)`$, $`(-2,-2)`$, $`(1,4)`$, $`(-1,-4)`$ | Proportional roots |

These constraints are proved in `Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas`.

## Non-reduced root systems and the BC_n case

The root systems $`BC_n`$ (sometimes written $`B_n C_n`$) are non-reduced: they
contain roots of the form $`\alpha`$ and $`2\alpha`$ simultaneously. They arise
naturally in two contexts:

1. **Relative root systems of unitary groups**: A quasi-split unitary group
   in $`2r+1`$ variables for a quadratic field extension has relative root
   system $`BC_r`$. Other unitary groups can have different relative root systems.
2. **Iwahori–Matsumoto classification**: The admissible parameters for Hecke algebras
   associated to $`BC_n`$ Coxeter systems include cases corresponding to the
   non-reduced root system.

Non-reduced root systems do not correspond to reductive algebraic groups in the usual
sense but do appear as relative root systems of non-split groups.

## Mathlib references

**Formal proof status.** The crystallographic and reduced conditions are
formalized by the cited definitions. This label does not certify the
relative-root examples or a classification theorem.

- `IsCrystallographic` — typeclass for crystallographic root pairings
- `RootPairing.IsReduced` — typeclass for reduced root pairings
- `RootPairing.linearIndependent_iff_coxeterWeightIn_ne_four` — criterion for linear independence
- `Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas` — Coxeter weight bounds

## Related nodes

- [[node:root_data.root_pairing|Root Pairings]]
- [[node:root_data.root_systems|Root Systems]]
- [[node:root_data.root_chains|Root Chains and the String Property]]
- [Classification of Irreducible Root Systems](https://github.com/Langlandsproject/Langlands/blob/64203c5ffe43d9cb599d3b13b68237fbae150c77/docs/knowledge/nodes/AlgebraicGroups.RootData/classification_of_root_systems.md)
