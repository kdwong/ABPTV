---
id: unitary_shimura.type_a_even_grassmann_multiplicity_one
title: Multiplicity one for the even-dimensional special orthogonal Grassmannian
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_even_grassmann_matrix_highest_weight
- unitary_shimura.type_a_orthogonal_block_exponential
- unitary_shimura.compact_coinduction_exactness
---

# Multiplicity one for the even-dimensional special orthogonal Grassmannian

**Proposition.** Let $`0\leq q\leq r`$. For any smooth
irreducible finite-dimensional representation $`V`$ of
$`\mathrm{SO}(2r)`$, the space of equivariant maps from $`V`$
to the functions on the canonical real Grassmannian of $`q`$-planes
has complex dimension at most one.

**Proof.** Suppose that there is a nonzero equivariant map.
Choose a highest-weight vector $`v`$ in the compatible paired
coordinates. The block subgroup and the paired Borel have
differentials which span the complexified compact Lie algebra.
Consequently a block-invariant linear functional is determined
by its value on $`v`$. Under Frobenius reciprocity, evaluation
at the identity identifies an equivariant map with a block-invariant
functional. Hence evaluation of the map at $`v`$ and at the identity
is an injection into $`\mathbb C`$. If there is no nonzero equivariant
map, the multiplicity space is zero. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAHighestWeightPairing.lean#L391) contains the formal proof of this independent result.
