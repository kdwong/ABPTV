---
id: unitary_shimura.split_metric_dual
title: The real Killing isomorphism in split coordinates
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_coroot_dual
- unitary_shimura.grading_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitMetricDual
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.split_metric_dual
---

# The real Killing isomorphism in split coordinates

**Proposition.** Let $`\Delta`$ be a basis of a finite restricted
root system spanning $`X`$. Let $`Z`$ be a real linear map of $`X^*`$
into a complex vector space with complex bilinear form $`\kappa`$.
Assume that $`\kappa(Z_x,Z_y)`$ is real for all $`x,y\in X^*`$ and
that, for every $`\alpha_i\in\Delta`$, there exists $`d_i>0`$ with

$$
 2\kappa(Z_x,Z_{\alpha_i^\vee})=d_i x(\alpha_i)\qquad(x\in X^*).
$$

There is a unique real linear isomorphism $`B:X\to X^*`$ with
$`\kappa(Z_{B\lambda},Z_y)=y(\lambda)`$ for all $`y,\lambda`$.
For every simple root,
$`2\langle\lambda,\alpha_i^\vee\rangle=d_i(B\lambda)(\alpha_i)`$.

**Proof.** Map $`x`$ to the functional $`y\mapsto\kappa(Z_x,Z_y)`$
on $`X^*`$. A vector in the kernel vanishes on every simple root
by the displayed formula, hence is zero. Equal finite dimensions
give bijectivity. Composing the inverse with the canonical map to
the double dual gives the asserted isomorphism. Injectivity gives
uniqueness. Substitution of $`x=B\lambda`$ and $`y=\alpha_i^\vee`$
gives the final identity. $`\square`$
