---
id: unitary_shimura.weyl_products
title: Weyl factorizations for standard Levi subgroups
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_chambers
- unitary_shimura.opposite_chambers
- unitary_shimura.parabolic_blocks
- unitary_shimura.transported_factors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylProducts
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_wall_inclusions
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_product
  - Langlands.RealCoveringGroups.StandardIntegral.transported_weyl_product
  - Langlands.RealCoveringGroups.StandardIntegral.relative_long_product
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Weyl factorizations for standard Levi subgroups

Let $`w_0=1,\space w_{i+1}=v_iw_i`$ for $`0\le i<n`$ with
$`\ell(w_n)=\sum_i\ell(v_i)`$. Suppose $`w_iJ\subset\Delta`$
at every indicated endpoint. Let $`Q_i`$ be the chambers
corresponding to the $`w_i`$. For a system of operators with
identity on equal chambers and composition on increasing
triples one has

$$
 T_{Q_n Q_0}=T_{Q_n Q_{n-1}}\cdots T_{Q_1 Q_0}.
$$

The identity holds after arbitrary changes of realization at
the chambers and scalar normalizations compatible with this
product. If $`w_n=w_Gw_J`$, the product is the long operator.

**Proof.** The inversion sets are nested by length additivity.
A relative wall corresponds to a root pairing positively with
the parameter. Its occurrence in $`Q_i`$ is equivalent to inversion
of that root by $`w_i`$. Hence the separating walls are nested,
and the increasing string theorem applies. Intermediate
changes of realization cancel in pairs. The theorem on the
extreme chambers identifies the endpoints of the long product.
$`\square`$
