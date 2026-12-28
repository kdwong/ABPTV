---
id: classical_and_exceptional_groups.spin_clifford_closure
title: The algebraic closure of the Clifford left multiplication representation
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.spin_vector_action
- classical_and_exceptional_groups.spin_normalizer_comparison
- classical_and_exceptional_groups.clifford_vector_products
- reductive_groups.rational_subgroup_closure
- affine_group_schemes.real_points_linear_representation
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinCliffordClosure
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.spinLeftMultiplicationMatrices
  - Langlands.ClassicalAndExceptionalGroups.injective_spinLeftMultiplicationMatrices
  - Langlands.ClassicalAndExceptionalGroups.continuous_spinLeftMultiplicationMatrices
  - Langlands.ClassicalAndExceptionalGroups.spinCliffordClosure
  - Langlands.ClassicalAndExceptionalGroups.smooth_spinCliffordClosure
  - Langlands.ClassicalAndExceptionalGroups.geometricallyConnected_spinCliffordClosure
  - Langlands.ClassicalAndExceptionalGroups.exists_spinCliffordClosure_realPoint
  - Langlands.ClassicalAndExceptionalGroups.spinCliffordClosure_coordinate_eq_zero
  - Langlands.ClassicalAndExceptionalGroups.spinCliffordClosure_polynomial_eq_zero
  - Langlands.ClassicalAndExceptionalGroups.exists_spinElement_of_spinCliffordClosure_realPoint
  - Langlands.ClassicalAndExceptionalGroups.nonempty_spinCliffordClosure_realPointMulHomeomorph
  - Langlands.ClassicalAndExceptionalGroups.nontrivial_spinCliffordClosure_complexCenter
verification:
  alignment: pending
---

# The algebraic closure of the Clifford left multiplication representation

**Proposition.** Let $`Q`$ be a real quadratic form on a
finite-dimensional vector space. Choose a basis of $`\mathrm{Cl}(Q)`$.
Left multiplication represents the real Spin group faithfully and
continuously by invertible matrices. Its Zariski closure in the general
linear group is a smooth affine real algebraic group. If the real Spin
group is connected, the closure is geometrically connected. Each Spin
matrix is the image of a real point of the closure. A regular function on
the general linear group that vanishes on all Spin matrices vanishes on
the closure over every commutative real algebra.

**Proof.** Left multiplication is an algebra homomorphism, and its
value at the Clifford identity recovers the multiplier. The associated
matrix entries depend linearly on the Clifford element, and the entries
of the inverse matrix depend continuously on its inverse in Spin.
Consequently the representation is faithful and continuous. Its image
in the coordinate-algebra point group has continuous evaluations.
The rational-subgroup closure theorem gives smoothness, geometric
connectedness in the connected case, and factorization of each Spin
matrix through the inclusion. The final assertion follows from the
description of the coordinate algebra of the closure as the quotient
by the ideal of functions vanishing on the original subgroup.
$`\square`$

**Proposition.** If $`Q`$ is nondegenerate on a nonzero space, the real
points of the closure are isomorphic as a topological group to the
original Clifford Spin group. If $`Q`$ represents $`1`$, the center of the
complex point group contains two distinct elements.

**Proof.** Substitute the generic matrix entries and their antipodes
into any polynomial in the entries of a matrix and its inverse.
Evaluation at a point then gives the entries of its matrix and inverse.
The preceding proposition shows that every such polynomial identity
on Spin holds on the closure. Let $`M`$ be the matrix of a real point
of the closure. Evaluation of its corresponding endomorphism at the
Clifford identity gives an element $`u`$ of the Clifford algebra. The
identity expressing that $`M`$ is left multiplication by $`u`$ is linear
in the entries of $`M`$. The analogous identity for $`M^{-1}`$ gives the
inverse multiplier $`u^{-1}`$. The linear identities for the even
subspace and reversion give that $`u`$ is even and
$`\mathrm{rev}(u)=u^{-1}`$. For each vector $`v`$, the identity
expressing that $`M L_v M^{-1}`$ lies in the linear subspace of left
multiplications by vectors is polynomial. Here $`L_v`$ denotes left
multiplication by $`v`$. Applying this identity also to $`M^{-1}`$ gives
equality of the vector subspace under conjugation. The Clifford
normalizer comparison therefore gives $`u\in\mathrm{Spin}(Q)`$.
The closure inclusion induces a closed embedding on real points.
Evaluation at the Clifford identity is continuous and inverts left
multiplication on its image, giving the topological isomorphism.

If $`Q(v)=1`$, the Clifford element $`(-v)v`$ equals $`-1`$ and belongs to
Spin. Its real point extends to a complex point whose matrix is
$`-I`$. Injectivity of the matrix realization on complex points shows
that this point is central. Its matrix differs from $`I`$, so it differs
from the identity. $`\square`$
