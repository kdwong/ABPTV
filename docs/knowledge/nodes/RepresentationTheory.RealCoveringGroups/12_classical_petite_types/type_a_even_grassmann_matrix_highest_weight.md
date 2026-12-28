---
id: unitary_shimura.type_a_even_grassmann_matrix_highest_weight
title: Matrix coordinates of an even orthogonal Grassmannian highest weight
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_grassmann_highest_weights
- unitary_shimura.type_a_even_block_matrix_lie_equiv
---

# Matrix coordinates of an even orthogonal Grassmannian highest weight

**Proposition.** Let $`0\leq q\leq r`$ and let $`V`$ be a smooth
irreducible finite-dimensional representation of $`\mathrm{SO}(2r)`$.
Let $`f`$ be a nonzero equivariant map from $`V`$ into the functions
on the canonical $`q`$th Grassmannian. The paired Grassmannian
highest-weight construction yields even dominant coordinates
vanishing beyond $`q`$ and a highest-weight vector $`v`$ with
$`f(v)(1)\ne 0`$. The equivalence from the complexified compact
tangent algebra to the paired matrices is the composition
$`F\circ\phi`$. Here $`\phi`$ is the standard matrix complexification
of the Cayley tangent and $`F`$ satisfies $`AC=CF(A)`$ for every complex
skew matrix $`A`$, with $`C`$ the standard paired change of basis.

**Proof.** In the block argument choose the literal matrix
complexification and the isotropic equivalence obtained from $`C`$.
The nonzero block-invariant functional is evaluation of $`f`$ at
the identity by Frobenius reciprocity. The block argument gives a
highest-weight vector on which this functional is nonzero and
gives the evenness, dominance, and support conditions. Retaining
the two matrix identities and this evaluation gives the claim.
$`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAHighestWeightPairing.lean#L253) contains the formal proof of this independent result.
