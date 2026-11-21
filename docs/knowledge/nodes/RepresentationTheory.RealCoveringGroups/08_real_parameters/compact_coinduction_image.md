---
id: unitary_shimura.compact_coinduction_image
title: The image of an induced map on smooth compact-finite functions
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_coinduction_exactness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionImage
  declarations:
  - Langlands.RealCoveringGroups.exists_equiv_smoothLocallyFinitePartMap_coind_range
verification:
  alignment: pending
---

# The image of an induced map on smooth compact-finite functions

**Proposition.** Let $i:C\to K$ be a smooth homomorphism of real Lie
groups, with $C$ compact. Let $q:V\to W$ be an intertwiner between
complex representations of $C$, and suppose that every vector of $V$
belongs to a finite-dimensional smooth $C$-subrepresentation. For a
$C$-representation $U$, denote by $F(U)$ the smooth locally finite
part of the space of functions $f:K\to U$ satisfying
$f(i(c)k)=c\cdot f(k)$, with the right translation action of $K$.
Then the inclusion $\operatorname{im}q\subseteq W$ induces a
$K$-isomorphism
$$
F(\operatorname{im}q)\simeq\operatorname{im}(F(q):F(V)\to F(W)).
$$
At each $k\in K$, the isomorphism sends the value $f(k)$ to its
image under $\operatorname{im}q\hookrightarrow W$.

**Proof.** Factor $q$ as the surjective map $V\to\operatorname{im}q$
followed by inclusion. The first map remains surjective on smooth
locally finite functions by
[[node:unitary_shimura.compact_coinduction_exactness|compact coinduction exactness]].
The map induced by inclusion is injective, since its values at each
point are obtained by applying an injective map. The composite acts
pointwise by $q$. Therefore the image of the induced inclusion is
exactly the image of $F(q)$. $\square$
