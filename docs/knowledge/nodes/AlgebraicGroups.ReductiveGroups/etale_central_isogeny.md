---
id: reductive_groups.etale_central_isogeny
title: Central isogenies from étale homomorphisms
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
- AlgebraicGroups.AffineGroupSchemes
uses:
- reductive_groups.central_isogeny_definition
- affine_group_schemes.open_group_hom
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.EtaleCentralIsogeny
  declarations:
  - Langlands.ReductiveGroups.hasCentralKernel_of_etale
  - Langlands.ReductiveGroups.isCentralIsogeny_of_etale
verification:
  alignment: pending
---

# Central isogenies from étale homomorphisms

**Proposition.** Let $`f\colon G\to H`$ be an étale homomorphism of affine
group schemes over a field $`k`$, with $`G`$ geometrically connected. Then
the kernel of $`G(T)\to H(T)`$ is central in $`G(T)`$ for every $`k`$-scheme
$`T`$. If $`G`$ and $`H`$ are locally of finite type over $`k`$ and $`H`$ is
geometrically connected, then $`f`$ is a central isogeny.

**Proof.** Fix a $`k`$-scheme $`T`$ and an element $`x`$ of the kernel on
$`T`$-points. The two maps $`G\times_k T\to G`$ obtained by multiplying
the first projection by $`x`$ on either side agree after composition
with $`f`$. Their equalizer is the pullback of the diagonal of $`f`$.
The diagonal is open because $`f`$ is étale, and closed because $`f`$ is
affine. The equalizer contains the identity section over $`T`$ and thus
meets every fiber of $`G\times_k T\to T`$. Each fiber is connected by
geometric connectedness, so the equalizer contains the whole fiber.
The resulting surjective open immersion is an isomorphism. Evaluation
on the graph of any $`y\in G(T)`$ gives $`yx=xy`$.

Under the additional hypotheses, $`f`$ is surjective by the universal
openness of étale morphisms and the surjectivity criterion for
geometrically connected targets. Its kernel scheme $`K`$ is affine and
étale over $`k`$, since it is the pullback of $`f`$ along the identity
section. An étale algebra over a field is finite. The isomorphism

$$
G\times_H G\longrightarrow G\times_k K,\qquad
(a,b)\longmapsto (b,b^{-1}a)
$$

identifies the second projection with the base change of
$`K\to\mathrm{Spec}\thinspace k`$. Thus the second projection is finite.
Finiteness descends along the faithfully flat affine morphism $`f`$, so
$`f`$ is finite. Together with flatness, surjectivity, and centrality,
this proves the central-isogeny assertion. $`\square`$
