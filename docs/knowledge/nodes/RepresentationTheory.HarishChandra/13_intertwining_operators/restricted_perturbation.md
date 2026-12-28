---
id: unitary_shimura.restricted_perturbation
title: Two opposite positive perturbations in restricted coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_iwasawa
- unitary_shimura.positive_parameter
- harish_chandra.positive_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.restricted_strict
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.opposite_weight
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.perturbations
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Two opposite positive perturbations in restricted coordinates

**Proposition.** Let $`x`$ belong to the closed positive chamber and
let $`y`$ belong to its interior. Every positive root takes a strictly
positive value on $`y`$. With the preceding coordinates,
$`y(\gamma_j)>0`$ if and only if $`\gamma_j\ne0`$, and the two triples

$$
 (N,A(x),A(y)),\qquad(\bar N,-A(x),-A(y))
$$

are positive perturbations.

**Proof.** A positive root is a nonzero linear combination of simple
roots with nonnegative coefficients. Its value at $`x`$ is nonnegative
and its value at $`y`$ is positive. Apply this assertion to each
nonzero restricted weight. For $`\bar N`$ the two signs cancel.
Commutativity follows from the abelian split subspace. $`\square`$
