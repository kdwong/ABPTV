---
id: harish_chandra.determinant_coefficients
title: Determinants of families with prescribed matrix coefficients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_density
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.DeterminantCoefficients
  declarations:
  - Langlands.HarishChandra.determinant_coefficients
  - Langlands.HarishChandra.specialized_surjective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Determinants of families with prescribed matrix coefficients

**Lemma.** Let $`U`$ be finite dimensional over $`\mathbb C`$ and $`R`$ a complex subalgebra of the functions on a set $`\Omega`$. If the scalar matrix coefficients of $`A(z)\in\mathrm{End}(U)`$ belong to $`R`$, so does $`\det A`$. Let $`S\subseteq\Omega`$ determine evaluation at $`x`$ on $`R`$, meaning that every $`f\in R`$ vanishing on $`S`$ vanishes at $`x`$. If $`A,B`$ have coefficients in $`R`$ and are conjugate on $`S`$, and $`A(x)`$ is the identity, then $`B(x)`$ is surjective.

**Proof.** Take the determinant of the matrix over $`R`$ in a fixed basis. Evaluation commutes with determinant. Apply the determining property to the difference of the two determinants. The second determinant has value one at $`x`$, giving invertibility. $`\square`$
