---
id: harish_chandra.compact_generation
title: Generation of regular sections from one fiber
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_orbits
- harish_chandra.regular_action
- harish_chandra.regular_vectors
- harish_chandra.compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactGeneration
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_generation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generation of regular sections from one fiber

Let $`V`$ be a space of regular sections on $`K`$ with values in an
$`H`$-module $`E`$, with rational translations $`\rho`$ and evaluation
$`q`$ whose translates separate vectors. Suppose $`W\subset V`$ is
stable under $`K`$ and under multiplication by all left $`H`$-invariant
regular functions on $`K`$. Assume $`W`$ is semisimple on restriction
to $`H`$.

**Lemma.** If $`q(W)=E`$, then $`W=V`$.

**Proof.** Choose an $`H`$-equivariant section $`s:E\to W`$ of $`q`$.
For $`v\in V`$ the function

$$
 F(k)=\rho(k^{-1})s(q(\rho(k)v))
$$

is regular, takes values in $`W`$, and is left $`H`$-invariant. Write
it as a finite sum $`\sum_i f_i(k)w_i`$ in a basis of a finite
dimensional space containing its image. Each $`f_i`$ is regular and
left $`H`$-invariant. Since $`q(\rho(k)F(k))=q(\rho(k)v)`$, multiplication
and addition of sections show that $`v=\sum_i f_iw_i\in W`$. $`\square`$
