---
id: unitary_shimura.type_a_even_paired_highest_weight_reflection
title: Reflection of the final coordinate of an even paired highest weight
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_last_plane_reflection_positive_roots
- unitary_shimura.type_a_even_block_matrix_lie_equiv
- unitary_shimura.type_a_orthogonal_reflection_complex_differential
---

# Reflection of the final coordinate of an even paired highest weight

**Proposition.** Use the paired isotropic coordinates and the positive
root spaces ordered by the heights $`h(i^\pm)=\pm(r+1-i)`$ in
dimension $`2(r+1)`$. Let $`V`$ be a finite-dimensional complex
representation of the orthogonal group with smooth special orthogonal
restriction. In the complexified matrix realization followed by the
paired change of basis, suppose that $`v\ne0`$ is annihilated by the
positive root matrices and has paired diagonal weight
$`(m_0,\ldots,m_r)`$. Let $`g`$ reflect the second axis of the final
coordinate plane. Then $`\rho(g)v`$ is nonzero, is annihilated by the
same positive root matrices, and has weight $`(m_0,\ldots,m_{r-1},-m_r)`$.

**Proof.** Let $`F`$ denote conjugation by the paired change of
basis $`C`$, so that $`AC=CF(A)`$. The relation $`RC=CD`$ with the
monomial reflection $`D`$ gives
$`(RAR)C=CD F(A)D`$. Since $`C`$ is invertible, conjugating a paired
root matrix in the original coordinates is equivalent to conjugating
by $`D`$ in the paired coordinates. This operation relabels and rescales
each paired root matrix. It preserves the positive root spaces
and fixes the paired diagonal generators except the final one,
which it negates. Apply the complexified differential identity
to $`g`$, using $`g^2=1`$. The former annihilation identities and the
diagonal eigenvalue identities give the assertions for $`\rho(g)v`$.
Since $`\rho(g)`$ is invertible, $`\rho(g)v`$ is nonzero. $`\square`$

The earlier Lean edition contains the proof in [`TypeAEvenPairedHighestWeightReflection.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAEvenPairedHighestWeightReflection.lean#L114).
