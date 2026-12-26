---
id: unitary_shimura.reductive_level_coroot_set
title: The original reductive componentwise tested coroot set
kind: definition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_tested_roots
  - unitary_shimura.cartan_involution_ideals
  - unitary_shimura.cartan_ideal_decomposition
  - unitary_shimura.compact_differential_derived_ideal
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveLevelCorootSet
  declarations:
    - Langlands.RealCoveringGroups.componentLevelCorootSet_eq_image
    - Langlands.RealCoveringGroups.reductiveLevelCorootSet
    - Langlands.RealCoveringGroups.finite_reductiveLevelCorootSet
    - Langlands.RealCoveringGroups.neg_mem_reductiveLevelCorootSet
    - Langlands.RealCoveringGroups.mem_reductiveLevelCorootSet_of_component_mem
    - Langlands.RealCoveringGroups.exists_component_levelCorootSet_of_mem
    - Langlands.RealCoveringGroups.reductiveLevelCorootSet_subset_complexifiedCartan
verification: {}
---

# The original reductive componentwise tested coroot set

Let $`L`$ be a finite-dimensional reductive real Lie algebra, let
$`D=[L,L]`$, and let $`\theta`$ be an automorphism whose restriction
to $`D`$ is a Cartan involution. Fix the prescribed Cartan subalgebra
$`\mathfrak b`$ of $`L`$.

**Definition.** For every original simple ideal $`I`$ of $`D`$, put
$`\mathfrak b_I=\mathfrak b\cap I`$, and let $`\theta_I`$ be the
actual restricted involution. Choose an auxiliary base of the original
root system of $`(I_{\mathbb C},\mathfrak b_{I,\mathbb C})`$. Let
$`D_I`$ be its original component tested coroot set: all noncompact
imaginary coroots in odd type $`B`$ and type $`G_2`$, and noncompact
long imaginary or compact strictly short imaginary coroots in every other
type. Define the original reductive tested coroot set to be

$$
D_{\mathrm{lev}}=
\bigcup_{I\text{ a simple ideal of }D}(\iota_I)_{\mathbb C}(D_I)
\subseteq L_{\mathbb C},
$$

where $`\iota_I:I\hookrightarrow D\hookrightarrow L`$ is the original
composite inclusion. The definition is independent of the auxiliary bases
by the previously established component base independence. No comparison
of lengths between different ideals occurs in this definition.

**Proposition.** The original reductive tested coroot set is finite.

**Proof.** The original simple ideals form an independent family of
nonzero subspaces of $`D`$. Choose a nonzero vector in each ideal.
The chosen vectors are linearly independent, so there are only finitely
many ideals, since $`D`$ is finite-dimensional. Each $`D_I`$ is finite,
being the image of a subset of its original finite root set. The displayed
union and its image under the original inclusions are therefore finite.
$`\square`$

**Proposition.** If the prescribed Cartan is stable under the original
involution, the original reductive tested coroot set is stable under negation.

**Proof.** Each actual ideal restriction preserves the prescribed Cartan
intersection. The original component tested coroot set contains both signs,
by the opposite-root sign and coroot identities. The original ideal and
derived inclusions are linear, so their complexifications preserve negation.
The defining union is therefore stable under negation. $`\square`$
