---
id: unitary_shimura.compact_positive_root_basis
title: The positive-root basis of the compact Lie algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.compact_rotation_generation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2, p. 717
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CompactRootBasis
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalLinearAction
  declarations:
  - Langlands.RealCoveringGroups.normalizedRootGenerator_opposite_eq_or_eq_neg
  - Langlands.RealCoveringGroups.linearIndependent_normalizedRootGenerators_positive
  - Langlands.RealCoveringGroups.span_normalizedRootGenerators_positive_eq_fixed
  - Langlands.RealCoveringGroups.compactRootBasis
  - Langlands.RealCoveringGroups.compactRootBasis_apply
verification:
  alignment: pending
---

# The positive-root basis of the compact Lie algebra

**Proposition.** Retain the hypotheses of the
[[node:unitary_shimura.semisimple_root_normalization|semisimple normalization theorem]]
and fix a base of the root system. A root is positive if its height,
the sum of its coordinates in the base, is positive. For each root
$`\alpha`$, let $`\phi_\alpha`$ be a nonzero normalized Lie homomorphism
and write $`Z_\alpha=\phi_\alpha(E-F)`$, where $`E`$ and $`F`$ are the
standard upper and lower generators of $`\mathfrak{sl}_2(\mathbb R)`$.
Then $`Z_{-\alpha}=\pm Z_\alpha`$, and the elements $`Z_\alpha`$ for
positive $`\alpha`$ form a basis of the fixed Lie subalgebra of the
Cartan involution.

If the normalized curves are realized in the compact covering
subgroup $`\widetilde K`$ and its projection to $`G`$ is smooth, their
tangent vectors at zero for the positive roots form a basis of
$`\mathrm{Lie}(\widetilde K)`$.

**Proof.** Precomposing $`\phi_\alpha`$ by negative transpose gives a
homomorphism for $`-\alpha`$ with the same compact generator. The sign
comparison for normalized homomorphisms at $`-\alpha`$ gives
$`Z_{-\alpha}=\pm Z_\alpha`$.

In a linear relation among the $`Z_\alpha`$ for positive roots, the sum
of the upper root vectors lies in the sum of the positive root spaces,
and the sum of the lower root vectors lies in the sum of the negative
root spaces. These two sums have zero intersection by the root-space
decomposition. The sum of the upper root vectors therefore vanishes,
so all coefficients vanish because the upper root vectors are
nonzero and belong to distinct root spaces. The span of the generators
for all roots is the fixed Lie subalgebra by the
[[node:unitary_shimura.compact_rotation_generation|span theorem]].
The opposite-root comparison shows that the positive-root generators
already span it.

The differential of the compact covering projection is injective and
its image is the fixed Lie subalgebra. It sends each compact rotation
tangent to the corresponding $`Z_\alpha`$. The basis therefore transfers
to $`\mathrm{Lie}(\widetilde K)`$. $`\square`$
