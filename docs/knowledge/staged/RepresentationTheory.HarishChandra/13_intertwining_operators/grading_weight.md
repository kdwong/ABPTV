---
id: unitary_shimura.grading_weight
title: The positive weight attached to a split grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.complex_split_coordinates
- unitary_shimura.split_coroot_dual
- unitary_shimura.positive_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingWeight
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.grading_weight
---

# The positive weight attached to a split grading

**Proposition.** Let $`Z:X^*\to\mathfrak t`$ be the real
split inclusion, extended complex linearly, and let $`\kappa`$
be a symmetric bilinear form real on real split elements.
Suppose that for every simple restricted coroot $`H_i`$ there
is $`d_i>0`$ such that $`2\kappa(H_i,Z(y))=d_i y(\alpha_i)`$.
If $`x`$ vanishes on the simple Levi roots and is positive on
the other simple roots, there is a unique $`\zeta\in X`$
such that

$$
 \kappa(Z(x),Z(y)+\mathrm i Z(z))
   =y(\zeta)+\mathrm i z(\zeta).
$$

The weight $`\zeta`$ vanishes on simple Levi coroots and is
positive on all other simple coroots.

**Proof.** The functional $`y\mapsto\kappa(Z(x),Z(y))`$ is
real linear, so the canonical double-dual isomorphism gives
a unique $`\zeta`$. Extend the identity by complex linearity.
Substitution of $`\alpha_i^\vee`$ and symmetry give
$`2\langle\zeta,\alpha_i^\vee\rangle=d_i x(\alpha_i)`$.
This proves the claimed signs. $`\square`$
