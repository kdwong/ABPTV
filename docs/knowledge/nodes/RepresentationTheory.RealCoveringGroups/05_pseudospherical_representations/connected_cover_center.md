---
id: unitary_shimura.connected_cover_center
title: The center of a connected double cover
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.covering_subgroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoverCenter
  declarations:
  - Langlands.RealCoveringGroups.center_eq_preimage_center_of_preconnected
verification:
  alignment: pending
---

# The center of a connected double cover

**Lemma.** Let $`E`$ be a connected Hausdorff topological group, and let
$`p:E\to G`$ be a surjective group homomorphism with kernel of order two.
Then $`Z(E)=p^{-1}(Z(G))`$.

**Proof.** Surjectivity gives $`p(Z(E))\subseteq Z(G)`$. Conversely, fix
$`x\in p^{-1}(Z(G))`$. The continuous map

$$
E\longrightarrow\ker p,\qquad y\longmapsto (yx)(xy)^{-1},
$$

takes values in a finite discrete subspace of $`E`$. It is therefore
constant, and its value at the identity is the identity. Thus $`x`$ commutes
with every $`y\in E`$. $`\square`$
