---
id: harish_chandra.component_polynomial
title: Evaluation of a grading polynomial at finite level
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.completed_grading
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ComponentPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.component_polynomial
  - Langlands.HarishChandra.Jacquet.component_zero_step
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation of a grading polynomial at finite level

**Lemma.** Let $`A`$ preserve the powers $`U_j=N^jV`$, with induced action $`\widehat A`$ on their inverse limit. For $`z=(z_j)`$ in that limit, if $`v`$ represents $`z_j`$ then $`p(A)v`$ represents $`(p(\widehat A)z)_j`$. Suppose $`d(\widehat A)z=0`$, $`z_j=0`$, and $`q(A)U_j\subset U_{j+1}`$ with $`(d,q)=1`$. Then $`z_{j+1}=0`$.

**Proof.** The component maps and the quotient projections intertwine $`A`$ with its induced maps, hence also intertwine their polynomials. A representative of $`z_{j+1}`$ belongs to $`U_j`$. Its class modulo $`U_{j+1}`$ is annihilated by both $`q`$ and $`d`$, hence vanishes by Bézout's identity. $`\square`$
