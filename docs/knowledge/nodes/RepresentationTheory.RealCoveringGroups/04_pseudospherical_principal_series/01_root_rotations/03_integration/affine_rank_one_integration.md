---
id: unitary_shimura.affine_rank_one_integration
title: Rank-one integration for the original real algebraic group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- affine_group_schemes.real_points_linear_representation
- unitary_shimura.linear_rank_one_integration
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.ambient_cartan_root_normalization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRankOneIntegration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineRootIntegration
  declarations:
  - Langlands.RealCoveringGroups.realMatrixComplexContinuousAlgHom
  - Langlands.RealCoveringGroups.injective_realMatrixComplexContinuousAlgHom
  - Langlands.RealCoveringGroups.continuous_realMatrixComplexContinuousAlgHom
  - Langlands.RealCoveringGroups.complexRepresentationOfRealMatrices
  - Langlands.RealCoveringGroups.injective_complexRepresentationOfRealMatrices
  - Langlands.RealCoveringGroups.continuous_complexRepresentationOfRealMatrices
  - Langlands.RealCoveringGroups.existsUnique_rankOneHom_of_algebraicGroup
  - Langlands.RealCoveringGroups.exists_ambient_cartan_root_rankOneHom_of_algebraicGroup
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Integration paragraph following (4.3), p. 710; rotation and square assertions following
      (4.7), p. 711
---

# Rank-one integration for the original real algebraic group

Let $`\mathbf G`$ be an affine group scheme of finite type over $`\mathbb R`$.
Equip the original real-point group $`G=\mathbf G(\mathbb R)`$ with the
regular-function topology and a compatible finite-dimensional boundaryless
real Lie-group structure. Let
$`T:\mathrm{Lie}(\mathrm{SL}_2(\mathbb R))\to\mathfrak{sl}_2(\mathbb R)`$
be the existing tangent isomorphism for the original real special linear group.

**Theorem.** For every real Lie algebra homomorphism
$`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$, there
exists a unique smooth group homomorphism

$$
\Phi:\mathrm{SL}_2(\mathbb R)\longrightarrow G
\quad\text{such that}\quad d\Phi_1=\varphi\circ T.
$$

Neither a faithful representation nor its smoothness is a hypothesis.
No connectedness, reductivity, or semisimplicity assumption is required.

**Proof.** Construct a faithful continuous real matrix representation
$`R:G\to\mathrm{GL}_n(\mathbb R)`$ by the algebraic embedding
theorem and the continuity theorem for the original real points. Extend
each matrix entry along $`\mathbb R\hookrightarrow\mathbb C`$ and use
the standard action of complex matrices on $`V=\mathbb C^n`$.
This gives a faithful continuous homomorphism into the actual units of
the complex continuous endomorphism algebra of $`V`$. Automatic smoothness
of continuous homomorphisms between finite-dimensional real Lie groups
makes this homomorphism smooth. The proved linear rank-one integration
theorem then constructs $`\Phi`$, its full differential, and uniqueness.
$`\square`$

**Source in ABPTV.** This establishes the standard Lie-theoretic
integration step in the paragraph following (4.3), p. 710, of
[ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), on the original
real algebraic group. The construction of the normalized Lie
homomorphism from the original algebraic root and its algebraic-coroot
comparison remain distinct assertions of the full root-rotation theorem.
The covering corollary also proves the rotation and square assertions
following (4.7), p. 711, for the constructed actual covering map.


**Corollary (the original central double cover).** Let
$`p:\widetilde G\to G`$ be the original smooth central double cover,
with a compatible finite-dimensional Hausdorff boundaryless real
Lie-group structure on its total group. Let
$`q:\widetilde{\mathrm{SL}}_2(\mathbb R)\to\mathrm{SL}_2(\mathbb R)`$
be the existing connected double cover, with nonidentity kernel element
$`z`$. For every $`\varphi`$ as in the theorem, there exist smooth group
homomorphisms $`\Phi`$ and $`\widetilde\Phi`$ such that

$$
d\Phi_1=\varphi\circ T,
\qquad p\circ\widetilde\Phi=\Phi\circ q.
$$

Let $`\widetilde r(t)`$ be the existing identity-based lift of the
standard matrix rotation and put
$`\gamma(t)=\widetilde\Phi(\widetilde r(t))`$. Then $`\gamma`$ is a
smooth one-parameter subgroup and

$$
\gamma(4\pi)=1,\qquad
\gamma(2\pi)=\widetilde\Phi(z),\qquad
\gamma(\pi)^2=\widetilde\Phi(z).
$$

Writing $`\epsilon`$ for the nonidentity element of $`\ker p`$, the map
$`\widetilde\Phi`$ fails to factor smoothly through $`q`$ if and only if
$`\gamma(\pi)^2=\epsilon`$. It factors smoothly through $`q`$ if and
only if $`\gamma(2\pi)=1`$.

**Proof.** Construct $`\Phi`$ by the theorem and apply the existing
smooth lifting and rotation theorem to that constructed map. Its
projection, period and endpoint identities give every assertion.
$`\square`$

This corollary constructs the curves in the actual total covering
group. It does not assert their membership in the inverse image of
the original compact subgroup or identify the projected endpoint
with an algebraic coroot; those comparisons retain their own
hypotheses and proofs in the full root-rotation theorem.


**Corollary (constructed normalized root map).** Retain the original algebraic group and Lie structure of the theorem. Suppose that $`\mathfrak g=\mathrm{Lie}(G)`$ has central solvable radical. Let $`\mathfrak b`$ be a splitting Cartan subalgebra of $`\mathfrak d=[\mathfrak g,\mathfrak g]`$. Let $`\theta`$ be a smooth group automorphism with smooth inverse such that its differential restricts to a Cartan involution on $`\mathfrak d`$ and acts as $`-1`$ on $`\mathfrak b`$. A Cartan involution here is an involutive Lie automorphism $`\tau`$ for which $`-B(X,\tau Y)`$ is positive definite, where $`B`$ is the intrinsic Killing form of $`\mathfrak d`$.

For every root $`\alpha`$ of $`(\mathfrak d,\mathfrak b)`$, there exist a nonzero normalized homomorphism $`\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ and its unique smooth integration $`\Phi_\alpha:\mathrm{SL}_2(\mathbb R)\to G`$. The homomorphism $`\varphi_\alpha`$ takes the standard diagonal generator to the canonical Lie algebra coroot, takes the upper generator to the $`\alpha`$-eigenspace and intertwines negative transpose with $`d\theta_1`$. The full differential satisfies $`d\Phi_{\alpha,1}=\varphi_\alpha\circ T`$. No normalized Lie homomorphism, integrating group map, faithful representation, ideal complement, or period is a hypothesis.

**Proof.** The checked reductive decomposition gives nondegeneracy of the Killing form on the actual derived ideal from central radical alone. Apply the [[node:unitary_shimura.semisimple_root_normalization|derived-Cartan normalization theorem]] there and then apply the original algebraic-group integration theorem to the constructed homomorphism. $`\square`$

The central-radical and supplied derived-Cartan hypotheses in this corollary are explicit. Their derivation and identification from the original algebraic group, and the comparison with its algebraic coroot, are not conclusions of the corollary.


**Corollary (the original ambient Cartan).** Retain the original algebraic group and Lie structure of the theorem, and suppose that the solvable radical of $`\mathfrak g=\mathrm{Lie}(G)`$ is central. Let $`\mathfrak a\subseteq\mathfrak g`$ be a splitting Cartan subalgebra. Let $`\theta`$ be a smooth group automorphism with smooth inverse whose differential is $`-1`$ on $`\mathfrak a`$ and restricts to a Cartan involution on the actual derived ideal.

For every root $`\alpha`$ of the original $`\mathfrak a`$, the intersection $`\mathfrak a\cap[\mathfrak g,\mathfrak g]`$ is a splitting Cartan subalgebra of the actual derived ideal, and the restriction of $`\alpha`$ is a nonzero root there. There exist a nonzero normalized Lie homomorphism $`\varphi_\alpha`$, satisfying the original $`\alpha`$-eigenspace equations on $`\mathfrak a`$, and its unique smooth integration $`\Phi_\alpha:\mathrm{SL}_2(\mathbb R)\to G`$, with full differential $`d\Phi_{\alpha,1}=\varphi_\alpha\circ T`$. The diagonal generator maps to the canonical Lie coroot of the restricted root, included into the original $`\mathfrak g`$.

**Proof.** Apply [[node:unitary_shimura.ambient_cartan_root_normalization|normalization for the original ambient Cartan]] and then the original algebraic-group integration theorem to the constructed homomorphism. $`\square`$

This corollary constructs the derived Cartan and its root; neither is supplied separately. The central-radical hypothesis, the identification of the ambient Cartan and its roots with the original algebraic torus, and the algebraic coroot comparison remain explicit obligations of the full root-rotation theorem.

The earlier Lean edition contains supporting arguments in [`AffineRankOneCover.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AffineRankOneCover.lean#L69).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AffineRootIntegration.lean#L163) includes supplementary proofs for this entry.
