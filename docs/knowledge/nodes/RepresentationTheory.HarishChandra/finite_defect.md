---
id: harish_chandra.finite_defect
title: A finite-dimensional space containing the errors in the scalar identities
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_span
- harish_chandra.compact_enlargement
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteDefect
  declarations:
  - Langlands.HarishChandra.finite_defect
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite-dimensional space containing the errors in the scalar identities

**Lemma.** Let $`L,D:\mathfrak g\to\mathrm{End}\thinspace V`$ be
linear, $`\mathfrak g`$ finite dimensional, and let $`\phi:V\to M`$
be linear. Suppose $`V=U+S`$ with $`S`$ finite dimensional
and $`\phi S=0`$. Fix a set $`\mathfrak b\subseteq\mathfrak g`$,
scalars $`c_Y`$, and an injective endomorphism $`T`$ of $`M`$.
For every $`Y\in\mathfrak b`$ assume

$$
 \phi L_Y v+T\phi(D_Y-c_Y)v=0\quad (v\in U),\qquad
 \phi L_Y V\subseteq T\phi V.
$$

Assume a locally finite representation $`\rho`$ of $`K`$ on $`V`$.
Given $`v_0\in V`$, there is a finite-dimensional $`F\subseteq\phi V`$
containing $`\phi\rho(K)v_0`$ and satisfying
$`\phi L_Y v+T\phi(D_Y-c_Y)v\in TF`$ for all $`v\in V`$ and $`Y\in\mathfrak b`$.

**Proof.** Take the sum of the span of $`\phi\rho(K)v_0`$,
$`\phi D_{\mathfrak g}S`$, and $`(T^{-1}(\phi L_{\mathfrak g}S))\cap\phi V`$,
where products denote linear spans and $`T^{-1}`$ denotes inverse
image. The last space is finite dimensional by injectivity.
Decompose $`v`$ into its two summands and use $`\phi S=0`$. $`\square`$
