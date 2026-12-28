---
id: unitary_shimura.borel_trace_normalization
title: The trace formula for Borel normalization
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_principal_series
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelTraceNormalization
  declarations:
  - Langlands.RealCoveringGroups.borel_logarithmic_root_sum_eq_trace_ad
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 8, normalization of induction
---

# The trace formula for Borel normalization

**Lemma (the normalizing character).** Let $`B`$ and $`G`$ be finite-dimensional
real Lie groups, let $`\mathfrak b`$ and $`\mathfrak g`$ be their Lie algebras,
and let $`j\colon B\to G`$ be a smooth homomorphism with injective differential.
Suppose that $`\mathfrak g`$ is split semisimple with split Cartan subalgebra
$`\mathfrak a`$ and

$$
dj(\mathfrak b)=\mathfrak a\oplus\bigoplus_{\alpha\in S}\mathfrak g_\alpha
$$

for a set $`S`$ of roots. Let $`A`$ be a real vector space, let
$`c\colon\mathfrak a\to A`$ be a linear isomorphism, and let
$`L\colon B\to A`$ be a smooth homomorphism into the additive group of $`A`$.
Suppose $`dL(Y)=c(dj(Y))`$ whenever $`dj(Y)\in\mathfrak a`$. Then for every
$`Y\in\mathfrak b`$,

$$
\mathrm{tr}_{\mathfrak b}(\mathrm{ad}Y)
=\sum_{\alpha\in S}\alpha(c^{-1}dL(Y)).
$$

**Proof.** On $`\mathfrak a`$ the adjoint action of a Cartan element is zero.
On each root space $`\mathfrak g_\alpha`$ its trace is the value of $`\alpha`$,
since each root space has dimension one. This proves the formula on
$`(dj)^{-1}\mathfrak a`$. Both sides vanish on brackets. Indeed, a commutator
of endomorphisms has trace zero, and $`A`$ is abelian. If $`X\in\mathfrak g_\alpha`$
and $`\alpha(H)\ne0`$ for $`H\in\mathfrak a`$, then
$`X=[H,X]/\alpha(H)`$. This proves the identity on the remaining summands.
$`\square`$
