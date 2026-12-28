---
id: unitary_shimura.covering_cartan_center_of_endpoint_squares
title: The covering Cartan centre from endpoint squares
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.connected_cover_center
- unitary_shimura.root_endpoint_and_weyl_comparisons
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
  declarations:
  - Langlands.RealCoveringGroups.coveringCartan_center_le_global_center_of_endpoint_squares
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The covering Cartan centre from endpoint squares

**Proposition.** Let $`p:\widetilde G\to G`$ be a connected Hausdorff double
cover of a real reductive Lie group with a normalized split root family.
Assume that the split Cartan is abelian, that the differential of the
Cartan involution negates its Lie algebra, and that every prescribed
endpoint $`\widetilde m_\alpha`$ has square different from $`1`$.
Then $`Z(\widetilde M)\subseteq Z(\widetilde G)`$ under the inclusion of
$`\widetilde M`$ in $`\widetilde G`$.

**Proof.** Fix $`x\in Z(\widetilde M)`$ and put $`g=p(x)`$. The adjoint action
of $`g`$ fixes the split Cartan Lie algebra pointwise. For each root $`\alpha`$
write $`(H_\alpha,E_\alpha,F_\alpha)`$ for the normalized rank-one triple,
and put $`Z_\alpha=E_\alpha-F_\alpha`$. The adjoint action of $`g`$ either
fixes or negates $`Z_\alpha`$. If it negates $`Z_\alpha`$, the signed
conjugation formula at $`\pi`$ gives
$`x\widetilde m_\alpha x^{-1}=\widetilde m_\alpha^{-1}`$. Centrality of $`x`$
in $`\widetilde M`$ would force $`\widetilde m_\alpha^2=1`$.
Thus the adjoint action fixes $`H_\alpha`$, $`Z_\alpha`$, and their bracket.
The identity

$$
E_\alpha=\tfrac12 Z_\alpha+\tfrac14[H_\alpha,Z_\alpha]
$$

shows that it fixes each upper root vector. These root vectors and the
split Cartan span the Lie algebra of $`G`$. Since $`G`$ is connected,
conjugation by $`g`$ is the identity, as its differential is the identity.
The inverse image of the base center is the covering center by
[[node:unitary_shimura.connected_cover_center|connectedness of the cover]].
Hence $`x\in Z(\widetilde G)`$. $`\square`$

