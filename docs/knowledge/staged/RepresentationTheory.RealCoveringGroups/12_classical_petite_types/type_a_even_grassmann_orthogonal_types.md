---
id: unitary_shimura.type_a_even_grassmann_orthogonal_types
title: Orthogonal Grassmannian types in even dimension
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_even_grassmann_matrix_highest_weight
- unitary_shimura.type_a_even_paired_highest_weight_reflection
- unitary_shimura.type_a_even_grassmann_multiplicity_one
- unitary_shimura.type_a_grassmann_reflection_evaluation
- unitary_shimura.orthogonal_fixed_reflection_extension
- unitary_shimura.orthogonal_disjoint_reflection_extension
---

# Orthogonal Grassmannian types in even dimension

**Proposition.** Let $`r\geq 1`$, and let $`V`$ be an irreducible
finite-dimensional complex representation of $`\mathrm O(2r)`$
with smooth special orthogonal restriction. Suppose $`V`$ embeds
into the functions on the canonical real Grassmannian of
$`q`$-planes, where $`0\leq q\leq r`$. Choose an irreducible
special orthogonal summand $`U`$ of highest weight $`(m_1,\ldots,m_r)`$.
If $`m_r=0`$, the special orthogonal restriction is irreducible
and the reflection in the second axis of the final plane fixes
the highest-weight line pointwise. If $`m_r\ne0`$, the restriction
is the direct sum of $`U`$ and the irreducible representation with
the opposite final weight coordinate. Two orthogonal types
occurring in these Grassmannians are equivalent if their connected
highest weights agree in the first $`r-1`$ coordinates and agree
in absolute value in the final coordinate.

**Proof.** Write $`g`$ for the indicated reflection. The reflected
space $`gU`$ is irreducible for the special orthogonal group, since
that group is normal. The nonzero sum $`U+gU`$ is invariant
under the special orthogonal group and $`g`$, hence under the
orthogonal group. Irreducibility gives $`V=U+gU`$.
The reflection changes only the sign of the final weight.
If the final coordinate is nonzero, the two highest weights
differ. Hence $`U`$ and $`gU`$ are inequivalent and their intersection
is zero.

If the final coordinate is zero, $`U`$ and $`gU`$ have the same highest
weight. Restriction to the special orthogonal group is injective
on the orthogonal Grassmannian functions. The multiplicity bound
for the connected Grassmannian therefore gives $`U=gU`$.
The highest-weight line is preserved by $`g`$. Choose a nonzero
vector on that line whose image under the given embedding has
nonzero value at the identity. Reflection fixes this evaluation,
so it acts by one on the line.

For two types with the same indicated profile, choose the
connected summands with matching signs. In the nonzero case
the equivalence of the two connected summands extends to the
orthogonal representations by pairing each with its disjoint
reflection. In the zero case choose the equivalence of connected
summands to carry one highest-weight vector to the other.
Both vectors are fixed by the reflection, so the fixed-vector
comparison gives an orthogonal equivalence. $`\square`$
