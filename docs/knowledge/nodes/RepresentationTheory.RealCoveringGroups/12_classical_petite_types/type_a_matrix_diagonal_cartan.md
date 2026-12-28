---
id: unitary_shimura.type_a_matrix_diagonal_cartan
title: The split diagonal Cartan of the real general linear Lie algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_diagonal_lie_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan
  declarations:
  - Langlands.RealCoveringGroups.typeAMatrixDiagonalCartan
  - Langlands.RealCoveringGroups.typeAMatrixDiagonal_bracket_entry
  - Langlands.RealCoveringGroups.isTriangularizable_typeAMatrixDiagonalCartan_comap
verification:
  alignment: pending
---

# The split diagonal Cartan of the real general linear Lie algebra

**Proposition.** Let $`J`$ be finite, let $`\mathfrak g`$ be the full matrix
Lie algebra on $`\mathbb R^J`$, and let $`\mathfrak a\subseteq\mathfrak g`$
be the subalgebra of diagonal matrices. The diagonal coordinate map
$`\mathfrak a\to\mathbb R^J`$ is a linear isomorphism. For $`H\in\mathfrak a`$
and $`X\in\mathfrak g`$,

$$
[H,X]_{ij}=(H_{ii}-H_{jj})X_{ij}\qquad(i,j\in J).
$$

The subalgebra $`\mathfrak a`$ is a split Cartan subalgebra. In any real
Lie algebra identified with $`\mathfrak g`$ by a Lie isomorphism, its
inverse image is a split Cartan subalgebra. This applies to the
general linear group through its units Lie equivalence.

**Proof.** The diagonal matrix of a coordinate vector gives the inverse
to the coordinate map. Multiplying a matrix by $`H`$ on the left
multiplies each row by its corresponding diagonal entry. Right
multiplication scales its columns by the corresponding entries.
Subtracting gives the displayed formula. The subalgebra $`\mathfrak a`$
is abelian. If $`X`$ normalizes $`\mathfrak a`$, then for $`i\ne j`$ the
$`(i,j)`$ entry of $`[E_{ii},X]`$ is zero. The formula gives $`X_{ij}=0`$,
so $`\mathfrak a`$ is self-normalizing. Finally, the matrix units form
a simultaneous real eigenbasis for the adjoint action of
$`\mathfrak a`$. A Lie isomorphism preserves the Cartan property and
transports this eigenbasis to its inverse image. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_a_matrix_diagonal_cartan.md) includes supplementary proofs for this entry.
