---
id: unitary_shimura.restricted_half_sum
title: The weighted restricted half sum and inverse roots
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_exponent
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedHalfSum
  declarations:
  - Langlands.RealCoveringGroups.restrictedHalfSum
  - Langlands.RealCoveringGroups.inversionShift
  - Langlands.RealCoveringGroups.restrictedHalfSum_sub
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The weighted restricted half sum and inverse roots

**Definition.** Let $`m`$ be a Weyl-invariant real function on a finite root system with a base. Put

$$
 \rho_m=\tfrac12\sum_{\alpha>0}m_\alpha\alpha,
 \qquad d_w=\sum_{\alpha>0,\space w^{-1}\alpha<0}m_\alpha\alpha .
$$

**Proposition.** For every Weyl element $`w`$ one has $`\rho_m-w\rho_m=d_w`$.

**Proof.** Reindex the second sum in $`2\rho_m-2w\rho_m`$ by $`w`$. A root on which positivity and transported positivity agree contributes zero. A positive root whose inverse image is negative contributes $`m_\alpha\alpha`$, and its negative contributes the same since reflection preserves the multiplicity. Thus the difference is $`2d_w`$. $`\square`$
