---
id: classical_and_exceptional_groups.spin_normalizer_comparison
title: The even norm-one normalizer description of the existing spin group
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.spin_vector_action
- classical_and_exceptional_groups.spin_reflection_action
- classical_and_exceptional_groups.clifford_twisted_center
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizerComparison
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.mem_lipschitzGroup_of_even_normalizes
  - Langlands.ClassicalAndExceptionalGroups.mem_spinGroup_iff_even_norm_one_normalizes
  - Langlands.ClassicalAndExceptionalGroups.coe_eq_one_or_neg_one_of_spinVectorAction_eq_one
  - Langlands.ClassicalAndExceptionalGroups.mem_lipschitzGroup_of_even_normalizes_over_field
  - Langlands.ClassicalAndExceptionalGroups.mem_spinGroup_iff_even_norm_one_normalizes_over_field
verification:
  alignment: pending
generality:
  reviewed: false
  prompt: Is the comparison on the original nontrivial finite real quadratic module, without redefining Spin or asserting the unrestricted Clifford normalizer is product-generated?
  verdict: Both implications are verified over fields of characteristic zero, including the original real quadratic space.
---

# The even norm-one normalizer description of the existing spin group

Let $`(M,Q)`$ be a nontrivial finite-dimensional quadratic space over a
field of characteristic zero with nondegenerate quadratic form. Write
$`\iota:M\to\mathrm{Cl}(Q)`$
for the existing Clifford map and $`\mathrm{Cl}^+(Q)`$ for its even
subalgebra. Let $`u`$ be a unit of the original Clifford algebra.

**Claim.** The existing product-generated Mathlib spin group contains $`u`$
if and only if

$$
u\in\mathrm{Cl}^+(Q),\qquad
\mathrm{rev}(u)u=1,\qquad
u\iota(M)u^{-1}=\iota(M).
$$

Reversion is the existing Clifford reversion. Normalization is equality of the
actual vector subspace under conjugation, not only forward inclusion.
No new Spin carrier or normalizer predicate is defined.

**Forward implication.** Existing spin-group membership gives evenness,
Clifford norm one, and preservation of the original vector subspace. On the
even algebra, Clifford conjugation is reversion, giving the displayed norm
condition.

**Reverse implication.** Conjugation by the even unit $`u`$ induces an
isometry of $`Q`$, as follows by squaring the vector inclusion. By the
[[node:classical_and_exceptional_groups.spin_reflection_action|Clifford action of reflections]],
there is a unit $`w`$ in the Lipschitz group whose twisted conjugation
induces this isometry. The grade involution fixes $`u`$. Thus $`w^{-1}u`$
acts trivially by twisted conjugation, and is scalar by the
[[node:classical_and_exceptional_groups.clifford_twisted_center|twisted centralizer calculation]].
Multiplying this scalar unit by an invertible
vector gives an invertible vector. Dividing by the same vector shows
that the scalar unit belongs to the Lipschitz group, and hence so does $`u`$.

The norm condition makes reversion the actual inverse of $`u`$, so both
unitary equations hold. Together with evenness and Lipschitz membership
these give membership in the Spin group.

The even restriction must not be omitted. The unrestricted normalizer can
contain inhomogeneous central Clifford units, so no unrestricted
normalizer/Lipschitz equality is asserted.

The [[node:classical_and_exceptional_groups.spin_vector_action|Clifford conjugation action]]
uses the finite dimensionality of the Clifford algebra and the induced topology
of the Spin group. The topology follows from the exterior-algebra comparison
and continuity of Clifford multiplication, reversion and the grade involution.

**Corollary.** If $`Q`$ is nondegenerate, every element of the real Spin
group that acts trivially on the vector space is equal to $`1`$ or $`-1`$.

**Proof.** Such an element is even and commutes with every Clifford
vector, so the twisted scalar-kernel theorem makes it a scalar $`c`$.
The reversion norm condition gives $`c^2=1`$. $`\square`$


