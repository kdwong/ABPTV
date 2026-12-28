---
id: unitary_shimura.coroot_restriction
title: Projection of simple complex coroots by restriction of roots
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.coroot_projection
- unitary_shimura.restricted_simple_expansion
- unitary_shimura.split_coroot_dual
- harish_chandra.cartan_killing_lengths
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CorootRestriction
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.restricted_length
  - Langlands.RealCoveringGroups.StandardIntegral.IsCorootProjection.of_restriction
---

# Projection of simple complex coroots by restriction of roots

**Theorem.** Let $`\mathfrak t`$ be a Cartan subalgebra of a complex
semisimple Lie algebra. Write $`Z(y)`$ for the image of a real
split direction $`y`$ in $`\mathfrak t`$ under a real linear
inclusion and $`\kappa`$ for the Killing form. Assume the following.

1. Every complex simple root restricts to zero or to a
nonnegative multiple of a positive restricted root.
2. Every simple restricted root occurs as the restriction of
a complex root.
3. The restricted reflections preserve the form on split
directions.
4. Every Cartan element annihilating the split directions
under $`\kappa`$ is in the compact subspace $`U`$.

Then every simple complex coroot is, modulo $`U`$, a
nonnegative real combination of the images $`H_i`$ of the simple
restricted coroots.

**Proof.** Fix a simple complex root $`\beta`$. Expand its
restriction as $`\sum_i c_i\alpha_i`$, with all $`c_i\ge0`$.
Put $`d=\kappa(H_\beta,H_\beta)`$ and
$`d_i=\kappa(H_i,H_i)`$. By the root square formula both are
strictly positive. Indeed, all roots are real on the split
directions and some root takes the value $`2`$ at $`H_i`$ by
the second hypothesis. By the two formulas for the form on
coroots,

$$
 2\kappa\left(H_\beta-\sum_i c_i\thinspace\frac d{d_i}H_i,Z(y)\right)
 =d\left(\beta(Z(y))-\sum_i c_i y(\alpha_i)\right)=0.
$$

The fourth hypothesis gives the assertion. $`\square`$
