---
id: unitary_shimura.type_a_diagonal_lie_cartan
title: The diagonal Cartan subalgebra in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.special_linear_cofactor_chart
- unitary_shimura.type_a_compact_weyl
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalLieCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalRootCoordinates
  declarations:
  - Langlands.RealCoveringGroups.typeADiagonalLieCartan
  - Langlands.RealCoveringGroups.typeADiagonalLieCartan_isCartan
  - Langlands.RealCoveringGroups.typeA_eigenvalue_two_support
  - Langlands.RealCoveringGroups.typeA_normalizedMatrixTriple_compactGenerator_sign
  - Langlands.RealCoveringGroups.typeADiagonalCartanIn
  - Langlands.RealCoveringGroups.typeADiagonalCartanIn_isCartan
  - Langlands.RealCoveringGroups.typeADiagonalCartanIn_bracket_entry
  - Langlands.RealCoveringGroups.typeADiagonalCartanIn_root_coordinates
  - Langlands.RealCoveringGroups.typeADiagonalRootDirection
  - Langlands.RealCoveringGroups.typeADiagonalRootDirection_matrix
  - Langlands.RealCoveringGroups.typeADiagonalRootDirection_difference
  - Langlands.RealCoveringGroups.exists_typeADiagonalCartanIn_root_of_pair
verification:
  alignment: pending
---

# The diagonal Cartan subalgebra in type A

Let $`J`$ be a finite coordinate set. For $`p,q\in J`$, let $`E_{pq}`$ denote
the elementary matrix in row $`p`$ and column $`q`$.

**Proposition.** Under the differential of matrix inclusion, the tangent
vectors of smooth curves through the identity in the determinant-one
diagonal subgroup are exactly the diagonal trace-zero matrices.

**Proof.** Each off-diagonal entry of a curve in the diagonal subgroup
vanishes identically, so its derivative vanishes. Conversely, let
$`X=\mathrm{diag}(x_j)_{j\in J}`$ have trace zero. The curve
$`t\mapsto\mathrm{diag}(\exp(tx_j))_{j\in J}`$ has determinant
$`\exp(t\sum_j x_j)=1`$. It passes through the identity and has
matrix derivative $`X`$ at zero. $`\square`$

**Proposition.** The diagonal trace-zero subalgebra $`\mathfrak a`$ is a
Cartan subalgebra of $`\mathfrak{sl}(J,\mathbb R)`$. If $`p\ne q`$ and a
matrix $`X`$ satisfies

$$
[E_{pp}-E_{qq},X]=2X,
$$

then $`X=X_{pq}E_{pq}`$.

**Proof.** The subalgebra $`\mathfrak a`$ is abelian and hence
nilpotent. If $`X`$ normalizes $`\mathfrak a`$, then for $`p\ne q`$ the
commutator $`[X,E_{pp}-E_{qq}]`$ belongs to $`\mathfrak a`$. Its $`(p,q)`$
entry is $`-2X_{pq}`$. Thus $`X`$ is diagonal, which proves that
$`\mathfrak a`$ equals its normalizer.

Write $`d_i`$ for the $`i`$th diagonal entry of $`E_{pp}-E_{qq}`$.
The $`(i,k)`$ entry of the equation in the statement gives
$`(d_i-d_k-2)X_{ik}=0`$. The difference $`d_i-d_k`$ equals two precisely
when $`(i,k)=(p,q)`$. All other entries of $`X`$ therefore vanish. $`\square`$

**Corollary.** Suppose $`p\ne q`$ and $`(H,E,F)`$ is a rank-one
triple with $`E\ne0`$, $`F=E^{\mathsf T}`$, and
$`[E_{pp}-E_{qq},E]=2E`$. Thus $`[E,F]=H`$ and $`[H,E]=2E`$.
Then $`E-F`$ is either $`E_{pq}-E_{qp}`$ or its negative.

**Proof.** By the proposition, $`E=cE_{pq}`$ for a nonzero real
scalar $`c`$. Hence $`F=cE_{qp}`$ and
$`H=c^2(E_{pp}-E_{qq})`$. The relation $`[H,E]=2E`$ gives
$`2c^3=2c`$. As $`c\ne0`$, one has $`c^2=1`$, and the conclusion
follows. $`\square`$

**Proposition.** Let $`D\colon\mathfrak g\to\mathfrak{sl}(J,\mathbb R)`$
be an isomorphism of finite-dimensional real Lie algebras and let
$`\mathfrak a`$ be the inverse image of the diagonal subalgebra under $`D`$.
Then $`\mathfrak a`$ is a Cartan subalgebra. Its roots are exactly the
functions $`H\mapsto (DH)_{pp}-(DH)_{qq}`$ for $`p\ne q`$.

**Proof.** An isomorphism preserves abelianness and the normalizer,
so the Cartan property follows from the first proposition. For a
root $`\alpha`$, choose a nonzero vector $`X`$ in its generalized root
space and an entry $`(p,q)`$ with $`(DX)_{pq}\ne0`$. For each
$`H\in\mathfrak a`$, some power of $`\mathrm{ad}(H)-\alpha(H)`$
annihilates $`X`$. On the $`(p,q)`$ matrix coefficient the same power acts
by multiplication by the corresponding power of
$`(DH)_{pp}-(DH)_{qq}-\alpha(H)`$. Consequently
$`\alpha(H)=(DH)_{pp}-(DH)_{qq}`$ for every $`H`$. Nonvanishing of the
root excludes $`p=q`$.

Conversely, the function associated with an ordered pair of distinct
coordinates is a weight because $`D^{-1}E_{pq}`$ is a nonzero joint
eigenvector. The function has value two at $`D^{-1}(E_{pp}-E_{qq})`$,
and hence is a root. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/type_a_diagonal_lie_cartan.md) includes supplementary proofs for this entry.
