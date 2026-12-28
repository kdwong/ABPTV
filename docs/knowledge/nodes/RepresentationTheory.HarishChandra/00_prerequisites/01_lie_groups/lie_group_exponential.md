---
id: unitary_shimura.lie_group_exponential
title: The Lie-group exponential and its one-parameter characterization
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.one_parameter_subgroups
- unitary_shimura.normalized_root_rotations
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Integration paragraph following (4.3), p. 710; equation (4.6), p. 711
generality:
  reviewed: true
  prompt: Is this the actual Lie-group exponential on the original carrier, constructed from the proved unique one-parameter subgroup rather than supplied independently?
  verdict: The definition uses the unique constructed smooth one-parameter subgroup on the original Lie group. The comparison and naturality statements use actual tangent derivatives. Joint smoothness of the exponential is not asserted.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponential
  declarations:
  - Langlands.RealCoveringGroups.lieGroupExp
  - Langlands.RealCoveringGroups.oneParameter_eq_lieGroupExp
  - Langlands.RealCoveringGroups.lieGroupExp_zero
  - Langlands.RealCoveringGroups.contMDiff_lieGroupExp_smul
  - Langlands.RealCoveringGroups.lieGroupExp_smul_add
  - Langlands.RealCoveringGroups.lieGroupExp_neg
  - Langlands.RealCoveringGroups.lieGroupExp_naturality
---

# The Lie-group exponential and its one-parameter characterization

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Integration paragraph following (4.3), p. 710; equation (4.6), p. 711. The exponential and its one-parameter characterization are standard Lie-theoretic background for these passages. The map `lieGroupExp` is `LieGroups.lieExp`, the exponential defined by the integral curve of the left invariant vector field.

Let $`G`$ be a Hausdorff real Lie group without boundary, with complete real normed model space. For each $`X\in\mathrm{Lie}(G)`$, let $`\gamma_X:\mathbb R\to G`$ be the unique smooth one-parameter subgroup satisfying $`d\gamma_{X,0}(1)=X`$, given by the existence and uniqueness theorem for one-parameter subgroups.

**Definition.** The Lie-group exponential is the map

$$
\exp_G:\mathrm{Lie}(G)\to G,\qquad \exp_G(X)=\gamma_X(1).
$$

**Theorem.** For every smooth one-parameter subgroup $`\gamma:\mathbb R\to G`$ with actual tangent generator $`X=d\gamma_0(1)`$, one has

$$
\gamma(t)=\exp_G(tX)\quad(t\in\mathbb R).
$$

In particular, $`\exp_G(0)=1`$ and $`\exp_G(-X)=\exp_G(X)^{-1}`$.

For each fixed $`X`$, the curve $`t\mapsto\exp_G(tX)`$ is smooth, and

$$
\exp_G((s+t)X)=\exp_G(sX)\exp_G(tX)\quad(s,t\in\mathbb R).
$$

Thus its restriction to each real line has exactly the smoothness and group
law of the constructed one-parameter subgroup.

**Theorem.** Let $`H`$ be another Lie group satisfying the same hypotheses, and let $`f:G\to H`$ be a smooth group homomorphism. Then

$$
f(\exp_G X)=\exp_H(df_1(X))\quad(X\in\mathrm{Lie}(G)).
$$

**Proof.** The curve $`s\mapsto\gamma(ts)`$ is a smooth one-parameter subgroup with actual generator $`tX`$. Uniqueness identifies it with $`\gamma_{tX}`$; evaluate at $`s=1`$. Reversal gives the inverse formula. The curve $`f\circ\gamma_X`$ has actual generator $`df_1(X)`$ by the chain rule. Apply uniqueness and evaluate at one to obtain naturality. $`\square`$

These assertions characterize the exponential pointwise and along each one-parameter subgroup. Joint smoothness as a function of $`X`$ is a separate assertion.

**Corollary (the prescribed root element).** Let $`p:\widetilde G\to B`$ be
Ma's existing central double cover of a group $`B`$, and let $`K,M\subseteq B`$
be subgroups. Give the original total group $`\widetilde G`$ and the original
inverse-image subgroup $`p^{-1}(K)`$ Hausdorff boundaryless real Lie-group
structures with complete model spaces, using the subgroup topology on
$`p^{-1}(K)`$. Suppose that its actual inclusion
$`\iota:p^{-1}(K)\to\widetilde G`$ is smooth. Let
$`\gamma:\mathbb R\to p^{-1}(K)`$ be an actual smooth one-parameter subgroup,
and assume $`\gamma(\pi)\in p^{-1}(M)`$. Put

$$
X=d\gamma_0(1),\qquad \widetilde Z=d\iota_1(X).
$$

Here $`X`$ is exactly the existing compact tangent generator, with the
basepoint identified by $`\gamma(0)=1`$. Then the prescribed root element
defined by that same curve satisfies

$$
\bigl(\widetilde m:\widetilde G\bigr)
=\exp_{\widetilde G}(\pi\widetilde Z).
$$

Only the group structure of $`B`$ is needed for this corollary.

**Proof.** The one-parameter characterization gives
$`\gamma(\pi)=\exp_{p^{-1}(K)}(\pi X)`$. Apply the actual inclusion,
then exponential naturality and real linearity of its actual derivative.
The prescribed element has this same underlying curve value by definition.
$`\square`$

This corollary does not prove the endpoint-membership assumption, the
existence of compatible subgroup Lie structures, or the smoothness of their
actual inclusion. It does not assume an exponential or the desired endpoint
equality.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LieGroupExponential.lean#L257) includes supplementary proofs for this entry.
