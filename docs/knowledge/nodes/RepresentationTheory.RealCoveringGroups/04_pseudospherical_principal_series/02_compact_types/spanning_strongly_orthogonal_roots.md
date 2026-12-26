---
id: unitary_shimura.spanning_strongly_orthogonal_roots
title: Compact Cartans from spanning strongly orthogonal roots
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_spectral_comparison
  - unitary_shimura.strongly_orthogonal_rotations
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpanningStronglyOrthogonalRoots
  declarations:
    - Langlands.RealCoveringGroups.selfCentralizing_compact_root_span_of_commonRootKernel_eq_bot
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact Cartans from spanning strongly orthogonal roots

Let $`\mathfrak g`$ be a finite-dimensional semisimple real Lie algebra,
let $`\mathfrak a`$ be a split Cartan subalgebra, and let
$`\vartheta`$ be a Lie algebra involution negating $`\mathfrak a`$.
Let $`S`$ be a finite strongly orthogonal family of roots. For each
$`\alpha\in S`$, choose a nonzero normalized root homomorphism
$`\varphi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$, carrying
the upper standard generator into the $`\alpha`$-root space and
intertwining negative transpose with $`\vartheta`$. Put
$`Z_\alpha=\varphi_\alpha(E-F)`$.

**Proposition.** If

$$
\bigcap_{\alpha\in S}\ker\alpha=0,
$$

then

$$
\lbrace X\in\mathfrak g:[Z_\alpha,X]=0\text{ for every }\alpha\in S\rbrace
=\mathrm{span}_{\mathbb R}\lbrace Z_\alpha:\alpha\in S\rbrace.
$$

In particular, this span is self-centralizing in the fixed Lie algebra.

**Proof.** The simultaneous Cayley theorem constructs a real Cartan
subalgebra $`\mathfrak b`$ whose underlying vector space is the sum of
the transported common root kernel and the span of the $`Z_\alpha`$.
The common root kernel is zero, so

$$
\mathfrak b=\mathrm{span}_{\mathbb R}\lbrace Z_\alpha:\alpha\in S\rbrace.
$$

If $`X`$ centralizes every $`Z_\alpha`$, it centralizes
$`\mathfrak b`$, and hence belongs to its normalizer. A Cartan
subalgebra is self-normalizing, so $`X\in\mathfrak b`$. Conversely,
strong orthogonality gives pairwise commutation of the normalized
compact generators, so their span centralizes every generator.
This proves the asserted equality. $`\square`$
