---
id: harish_chandra.osborne_trace
title: Vanishing of the graded quotient by a trace criterion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_matrix
- harish_chandra.osborne_products
- harish_chandra.commuting_powers
- harish_chandra.osborne_symbols
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneTrace
  declarations:
  - Langlands.HarishChandra.Osborne.degree_of_traces
  - Langlands.HarishChandra.Osborne.degree_of_triangular
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Vanishing of the graded quotient by a trace criterion

**Proposition.** Let $`\sigma`$ be a representation of $`\mathfrak g`$, $`W`$ a subspace, and $`i\colon\mathfrak n^-\to\mathfrak g`$ a homomorphism. Write $`F_m=U_{\leq m}(\mathfrak g)W`$, $`R_0=0`$, and $`R_{m+1}=F_m+i(\mathfrak n^-)F_m`$. Let $`L`$ be a subspace on which the degree-one symbols acting on the graded quotient vanish. Suppose that $`A`$ is a finite square matrix over $`\mathfrak g`$ whose off-diagonal entries lie in $`L`$ and whose diagonal entries span $`\mathfrak g`$ modulo $`L`$. If $`\mathrm{tr}(\sigma(A)^d)`$ preserves $`W`$ for each $`d>0`$, then $`F_N=R_N`$ for some $`N`$. In particular one can take $`L=i(\mathfrak n^-)+\mathrm{span}(S)`$ whenever each $`\sigma(X)`$ with $`X\in S`$ preserves $`W`$.

**Proof.** Modulo $`L`$, the matrix of symbols is diagonal and the diagonal entries span the image of the symbol map. The trace lemma gives vanishing of every positive power sum on the image of $`W`$ in degree zero. The commuting powers lemma therefore kills all sufficiently long products of symbols on that image. The description by words gives the asserted equality. Symbols of vectors preserving $`W`$, and symbols in $`i(\mathfrak n^-)`$, vanish by the filtration identities. $`\square`$
