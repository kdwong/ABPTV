---
id: unitary_shimura.original_cartan_rank_one_calculations
title: Squares and conjugation of lifted coroot elements
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.algebraic_root_homomorphisms
  - unitary_shimura.root_endpoint_and_weyl_comparisons
  - unitary_shimura.integrated_root_rotation_periods
  - unitary_shimura.compact_cover_connectedness
  - unitary_shimura.covering_cartan_endpoint_generation
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalEndpointCommutatorAssembly
  declarations:
    - Langlands.RealCoveringGroups.exists_original_metaplectic_root_criterion
    - Langlands.RealCoveringGroups.exists_original_prescribedRootElements_commutator
    - Langlands.RealCoveringGroups.commutatorElement_original_endpoints_of_tangent_comparisons
    - Langlands.RealCoveringGroups.commutatorElement_original_coroots_eq_normalized
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Equations (3.3) and (3.6), pp. 707–708
---

# Squares and conjugation of lifted coroot elements

Let $`G`$ be the group of real points of a simple simply connected split
algebraic group. Fix a split Cartan subgroup $`A`$ and a connected double
cover $`p:\widetilde G\to G`$.
Write $`M=\lbrace a\in A:a^2=1\rbrace`$, $`\widetilde M=p^{-1}(M)`$, and let $`z`$ be the
nonidentity element of the covering kernel. For every root $`\alpha`$,
write $`\widetilde m_\alpha`$ for the value at $`\pi`$ of its normalized lifted
root rotation. Then $`p(\widetilde m_\alpha)=\alpha^\vee(-1)`$.
Let $`t(\alpha)`$ be the ratio of the squared length of a long root to
that of $`\alpha`$, and write $`\langle\alpha,\beta^\vee\rangle`$ for the
integer defined by $`\alpha(\beta^\vee(s))=s^{\langle\alpha,\beta^\vee\rangle}`$.

**Lemma.** For every root $`\alpha`$, one has
$`\widetilde m_\alpha^2=z^{t(\alpha)}`$. For every pair of roots $`\alpha,\beta`$,
one has

$$
\widetilde m_\beta\widetilde m_\alpha\widetilde m_\beta^{-1}
=\widetilde m_\alpha^{(-1)^{\langle\alpha,\beta^\vee\rangle}}.
$$

**Proof.** The adjoint action of $`\beta^\vee(-1)`$ on the two root spaces
for $`\alpha`$ and $`-\alpha`$ multiplies both by the sign
$`(-1)^{\langle\alpha,\beta^\vee\rangle}`$. It therefore multiplies the compact
rank-one generator by this sign. Uniqueness of one-parameter subgroups in
the covering Lie group gives the conjugation identity at time $`\pi`$.
[[node:unitary_shimura.algebraic_root_homomorphisms]]
[[node:unitary_shimura.root_endpoint_and_weyl_comparisons]]

Let $`r`$ be the rank of the root system. The $`r`$ simple lifted coroot
elements generate $`\widetilde M`$, by connectedness of the compact
inverse image and the generation theorem. The split Cartan has $`2^r`$
square-one points, so $`\widetilde M`$ has order $`2^{r+1}`$. If all the
simple lifted coroot elements had square $`1`$, the conjugation identity
would make them commute. They would then generate a group of order at
most $`2^r`$, a contradiction.
[[node:unitary_shimura.compact_cover_connectedness]]
[[node:unitary_shimura.covering_cartan_endpoint_generation]]

Every square belongs to $`\lbrace1,z\rbrace`$. The Weyl group is transitive on each
root length, and the square is unchanged by Weyl conjugation of the
lift. If the system has two root lengths, choose adjacent simple roots
$`\alpha`$ long and $`\beta`$ short. Their Cartan integers are
$`\langle\alpha,\beta^\vee\rangle=-t(\beta)`$ and
$`\langle\beta,\alpha^\vee\rangle=-1`$. The two orders of their commutator
are inverses, and the commutator belongs to $`\lbrace1,z\rbrace`$. The conjugation
identity therefore gives
$`\widetilde m_\beta^2=(\widetilde m_\alpha^2)^{t(\beta)}`$.
Since some simple lifted coroot element has square $`z`$, the long-root
square is $`z`$. In the one-length case the same conclusion follows
directly from Weyl transitivity. This proves the square formula. $`\square`$
[[node:unitary_shimura.root_endpoint_and_weyl_comparisons]]

The full rotation through $`2\pi`$ generates the kernel of the universal
rank-one cover over $`\mathrm{SL}_2(\mathbb R)`$. Its image is
$`\widetilde m_\alpha^2`$. Thus the normalized rank-one lift descends
precisely when this square is $`1`$.
[[node:unitary_shimura.integrated_root_rotation_periods]]

**Corollary.** Normalize the form $`(\space,\space)`$ on the rational coroot space so
that the coroot of a long root has squared length $`2`$. For every pair of
roots $`\alpha,\beta`$, the commutator of the prescribed lifts is
$`z^{(\alpha^\vee,\beta^\vee)}`$.

**Proof.** Signed conjugation gives commutator $`1`$ for an even Cartan
integer and $`\widetilde m_\alpha^2`$ for an odd Cartan integer. The square
formula gives the exponent $`t(\alpha)\langle\alpha,\beta^\vee\rangle`$.
By the normalized root-to-coroot identity, this is
$`(\alpha^\vee,\beta^\vee)`$. $`\square`$
