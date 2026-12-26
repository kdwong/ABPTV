---
id: unitary_shimura.pseudospherical_linear_action
title: The prescribed linear action on the compact Lie algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_positive_root_basis
- unitary_shimura.pseudospherical_endpoint_relations
- unitary_shimura.normalized_root_rotation_sign
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proposition 5.2 and equation (5.3), pp. 716-717
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalLinearAction
  declarations:
  - Langlands.RealCoveringGroups.pseudosphericalLinearAction
  - Langlands.RealCoveringGroups.pseudosphericalLinearAction_apply_root
  - Langlands.RealCoveringGroups.exists_lieHom_agreeing_with_endpoints_iff
verification:
  alignment: pending
---

# The prescribed linear action on the compact Lie algebra

**Definition.** Retain the hypotheses of the
[[node:unitary_shimura.compact_positive_root_basis|positive-root basis theorem]].
Write $`z_\alpha`$ for the tangent at zero to the normalized lifted
rotation $`\gamma_\alpha`$, and write
$`m_\alpha=\gamma_\alpha(\pi)\in\widetilde M`$. Let $`\delta`$ be a
representation of $`\widetilde M`$ on a complex vector space $`V`$.
Define the real linear map
$`D:\mathrm{Lie}(\widetilde K)\to\mathrm{End}_{\mathbb C}(V)`$
by its values on the positive-root basis

$$
D(z_\alpha)=T_\alpha,\qquad
T_\alpha=\frac{\delta(m_\alpha)-\delta(m_\alpha^{-1})}{4}.
$$

**Proposition.** The identity $`D(z_\alpha)=T_\alpha`$ holds for every
root $`\alpha`$. A real Lie algebra homomorphism with these values
exists if and only if

$$
D([z_\alpha,z_\beta])=[T_\alpha,T_\beta]
$$

for every pair of positive roots $`\alpha,\beta`$. Here the bracket on
$`\mathrm{End}_{\mathbb C}(V)`$ is the commutator.

**Proof.** The compact generators for opposite roots agree up to sign.
By the
[[node:unitary_shimura.normalized_root_rotation_sign|sign comparison for the curves]],
the same sign relates their tangents, and their endpoints are either
equal or inverse according to that sign. Replacing an endpoint by its
inverse negates the prescribed operator. Linearity of $`D`$ now gives
the asserted identity for the negative roots.

A Lie algebra homomorphism with the stated values must equal $`D`$
as a linear map because its values on the positive-root basis are
specified. Conversely, the difference
$`(X,Y)\mapsto D([X,Y])-[D(X),D(Y)]`$ is real bilinear. If it vanishes
on all pairs of positive-root basis elements, it vanishes identically.
Thus $`D`$ is a Lie algebra homomorphism under the stated condition.
$`\square`$
