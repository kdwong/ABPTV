---
id: unitary_shimura.original_split_cartan_centers
title: The covering Cartan centres in simply laced type and type G₂
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.connected_cover_center
- unitary_shimura.original_compact_cartan_contains_center
- unitary_shimura.covering_cartan_center_of_endpoint_squares
- unitary_shimura.original_cartan_rank_one_calculations
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanCenters
  declarations:
  - Langlands.RealCoveringGroups.original_splitCartan_centers_of_simplyLaced_or_G2
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 3.12, p. 709
tags:
- unitary-shimura
- abptv
---

# The covering Cartan centres in simply laced type and type $`G_2`$

**Lemma (ABPTV 3.12).** Let $`G`$ be the group of real points of a split,
simple, simply connected algebraic group, and let $`p:\widetilde G\to G`$ be its
connected double cover. Let $`B`$ be the group of real points of a Borel subgroup
defined over $`\mathbb R`$, and let $`\theta`$ be a Cartan involution. Put
$`A=B\cap\theta(B)`$, $`M=A\cap G^\theta`$, and let $`A^0`$ be the identity component
of $`A`$. Write $`\widetilde M=p^{-1}(M)`$ and $`\widetilde A=p^{-1}(A)`$. If the split
root system has equal root lengths or is of type $`G_2`$, then, as subgroups of
$`\widetilde G`$,

$$
Z(\widetilde M)=Z(\widetilde G),\qquad
Z(\widetilde A)=Z(\widetilde G)s(A^0),
$$

where $`s\colon A^0\to\widetilde A`$ is the continuous homomorphic section of $`p`$
over $`A^0`$.

**Proof.** By the root-length criterion, every root is metaplectic. Thus, for
every root, the square of its lifted rank-one endpoint is the nonidentity
element of $`\ker p`$. The
[[node:unitary_shimura.covering_cartan_center_of_endpoint_squares|centre inclusion from the endpoint squares]]
gives $`Z(\widetilde M)\subseteq Z(\widetilde G)`$. In the other direction,
$`Z(G)\subseteq M`$, and $`Z(\widetilde G)=p^{-1}(Z(G))`$ by connectedness of the
cover. Hence $`Z(\widetilde G)\subseteq Z(\widetilde M)`$.

The positive real split torus $`A^0`$ is isomorphic to an additive real vector
group by its logarithm. Consequently the inclusion $`A^0\hookrightarrow G`$ has
a unique continuous lift $`s`$ through the identity. Uniqueness of lifts on
$`A^0\times A^0`$ gives $`s(ab)=s(a)s(b)`$ for every $`a,b\in A^0`$. For any
$`y\in\widetilde A`$, the maps $`a\mapsto ys(a)`$ and $`a\mapsto s(a)y`$ project to
the same map because $`A`$ is abelian. They agree at the identity, so uniqueness
of lifts gives $`s(A^0)\subseteq Z(\widetilde A)`$.

Since $`A=MA^0`$, every $`x\in Z(\widetilde A)`$ admits $`a\in A^0`$ with
$`p(x)a^{-1}\in M`$. Then $`xs(a)^{-1}\in Z(\widetilde A)\cap\widetilde M`$, hence
$`xs(a)^{-1}\in Z(\widetilde M)=Z(\widetilde G)`$. Conversely, both
$`Z(\widetilde G)`$ and $`s(A^0)`$ are contained in $`Z(\widetilde A)`$. $`\square`$
