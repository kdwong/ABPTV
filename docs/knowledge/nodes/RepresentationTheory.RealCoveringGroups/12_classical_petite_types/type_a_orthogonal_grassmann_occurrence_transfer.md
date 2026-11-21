---
id: unitary_shimura.type_a_orthogonal_grassmann_occurrence_transfer
title: Orthogonal Grassmannian occurrence across degrees
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_grassmann_smaller_occurrence
- unitary_shimura.type_a_even_grassmann_restriction_cases
- unitary_shimura.type_a_even_paired_highest_weight_uniqueness
- unitary_shimura.type_a_even_grassmann_extension
- unitary_shimura.type_a_odd_grassmann_orthogonal_types
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannFirstOccurrence
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddGrassmannFirstOccurrence
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannWeight_with_orthogonalOccurrence
  - Langlands.RealCoveringGroups.exists_typeAOddGrassmannWeight_with_orthogonalOccurrence
verification:
  alignment: pending
---

# Orthogonal Grassmannian occurrence across degrees

**Proposition.** Let $K=\mathrm O(n)$, and let $P_a$ be the right translation representation on complex-valued functions on the Grassmannian of $a$-planes, for $0\leq a\leq\lfloor n/2\rfloor$. The coordinate $a$-plane is spanned by the first vectors of the first $a$ ordered rotation planes. Let $V$ be a finite-dimensional irreducible complex representation of $K$ whose restriction to $\mathrm{SO}(n)$ is smooth, and suppose that $V$ occurs in $P_q$. Fix an irreducible special orthogonal summand of $V$. Its canonical paired highest weight $m$ has even integral coordinates, vanishes beyond the first $q$ coordinates, and satisfies $|m_j|\leq m_i$ for $i<j$. In odd dimension all coordinates are nonnegative. If $p$ contains the support of $m$ and, in even dimension, the final coordinate of $m$ is zero, then $V$ embeds in the smooth compact-finite functions in $P_p$. In particular, $V$ embeds in the smooth compact-finite functions in every degree $p>q$.

**Proof.** In odd dimension the restriction of $V$ to the special orthogonal group is irreducible. The connected Grassmannian occurrence theorem identifies its paired weight and gives a connected embedding in degree $p$. The central element $-I$ acts trivially, so the embedding extends to the orthogonal group. The extension of quotient functions preserves smoothness and compact finiteness.

In even dimension let $W$ be the chosen special orthogonal summand, and choose the paired highest-weight vector $v$ given by the restriction comparison. The ordered rotations identify its weight with that obtained from connected occurrence in degree $q$. The connected transfer gives an embedding of $W$ in degree $p$. In that degree, identity evaluation on the canonical highest-weight line determines each connected intertwiner. The line is the same as the line spanned by $v$, since the ordered plane generators agree. The zero final coordinate implies that $W$ is the full special orthogonal restriction of $V$ and that the final-plane reflection fixes the image of $v$. Therefore the connected map in degree $p$ extends equivariantly to $K$, and the extension is smooth and compact-finite. If $p>q$, then $q$ is strictly less than the number of planes and the support condition already forces the final coordinate to vanish. $\square$
