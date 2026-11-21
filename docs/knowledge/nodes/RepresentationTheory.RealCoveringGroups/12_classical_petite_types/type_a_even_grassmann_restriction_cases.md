---
id: unitary_shimura.type_a_even_grassmann_restriction_cases
title: Restriction of an irreducible even orthogonal Grassmannian type
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_even_grassmann_matrix_highest_weight
- unitary_shimura.type_a_even_grassmann_multiplicity_one
- unitary_shimura.type_a_even_reflected_connected_summand
- unitary_shimura.paired_highest_weight_grading_line
- unitary_shimura.type_a_grassmann_reflection_evaluation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannOrthogonalTypes
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannRestriction_cases
verification:
  alignment: pending
---

# Restriction of an irreducible even orthogonal Grassmannian type

**Proposition.** Let an irreducible orthogonal type $V$ occur in
the canonical real Grassmannian of $q$-planes in dimension $2(r+1)$.
Suppose its special orthogonal restriction is smooth. Fix an
irreducible connected summand $W$ and an injective intertwiner
$j:W\to V$. There is a canonical paired highest-weight vector
$v\in W$ of weight $m$ with nonzero Grassmannian coefficient at
the identity. Write $g$ for the reflection in the second axis of
the final plane. If the final coordinate of $m$ is zero, $j$ is
surjective and $\rho(g)j(v)=j(v)$. If the final coordinate is
nonzero, the ranges of $j$ and $\rho(g)j$ are disjoint.

**Proof.** In the zero case the reflected summand has the same
paired highest weight. Choose the special orthogonal equivalence
sending the chosen vector to its counterpart. The two resulting
maps into the connected Grassmannian functions agree at the identity
on $v$, because reflection preserves that evaluation. Evaluation
on $v$ is injective, so the maps agree. Injectivity of restriction
gives the fixed vector and equality of the ranges. That range is
then invariant under the orthogonal group and is all of $V$.

In the nonzero case suppose the two ranges meet nontrivially.
They coincide by irreducibility. The maximal real part of the
grading eigenvalue on the common image can therefore be computed
in either summand. The two values differ by twice the final
coordinate, since the height of the last positive label is one.
This contradicts nonvanishing of the final coordinate. $\square$
