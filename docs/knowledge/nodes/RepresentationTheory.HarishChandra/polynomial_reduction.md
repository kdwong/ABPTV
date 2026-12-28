---
id: harish_chandra.polynomial_reduction
title: Controlling the constant term by a polynomial relation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_span
- harish_chandra.finite_regular_span
- harish_chandra.polynomial_vectors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PolynomialReduction
  declarations:
  - Langlands.HarishChandra.regularSpan.absorb_regular
  - Langlands.HarishChandra.polynomialVectors.linear_value
  - Langlands.HarishChandra.polynomialVectors.reduce_finite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Controlling the constant term by a polynomial relation

**Proposition.** Let $`T`$ be an endomorphism of a vector space $`M`$
and let $`R=\mathcal R_T(F)`$ as in [[node:harish_chandra.regular_span]].
Let $`U`$ be finite dimensional. Suppose that $`g`$ is a linear map
from vector functions on the line to $`M`$ with $`g(tx)=Tg(x)`$.
Write $`f(u)=g(t\mapsto u)`$. If each $`u\in U`$ admits a polynomial
section $`x`$ with $`x(0)=u`$ and $`g(x)\in R`$, then $`f(U)\subseteq R`$.

**Proof.** Let $`A=f(U)`$. On polynomial sections $`g`$ takes values in
$`\mathcal R_T(A)`$ by linearity and the parameter identity. Writing
$`x(t)=u+ty(t)`$ thus gives $`A\subseteq R+T\mathcal R_T(A)`$. By the
finite covering assertion of [[node:harish_chandra.finite_regular_span]]
there is a finite-dimensional $`W\subseteq A+TW`$ with
$`A\subseteq R+TW`$. Then $`W\subseteq R+TW`$, hence $`W\subseteq R`$
by the same lemma. Stability of $`R`$ gives $`A\subseteq R`$. $`\square`$
