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

Let $i:C\to K$ be a smooth homomorphism of real Lie groups with $C$ compact. For a complex
$C$-representation $U$, let $F(U)$ denote the smooth locally finite part for right translation on
functions satisfying $f(i(c)k)=c\cdot f(k)$.

**Proposition.** If $q:V\to W$ is a $C$-equivariant linear map and every vector of $V$ belongs to a
finite-dimensional smooth $C$-subrepresentation, pointwise inclusion induces a $K$-isomorphism
$F(\operatorname{im}q)\simeq\operatorname{im}F(q)$.

**Proof.** The factorization $V\twoheadrightarrow\operatorname{im}q\hookrightarrow W$ induces a
surjection by [[node:unitary_shimura.compact_coinduction_exactness|compact coinduction exactness]],
followed by an injection since the inclusion acts pointwise. Their composite is $F(q)$, giving the
asserted isomorphism. $\square$
