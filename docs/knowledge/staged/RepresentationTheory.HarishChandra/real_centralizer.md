---
id: harish_chandra.real_centralizer
title: Real and imaginary parts of a compact centralizing direction
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lie_centralizer
- harish_chandra.complex_span_parts
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealCentralizer
  declarations:
  - Langlands.HarishChandra.real_centralizer
---

# Real and imaginary parts of a compact centralizing direction

**Lemma.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair.
Suppose a conjugate-linear bracket-preserving map fixes a
subset $`S\subset\mathfrak g`$ pointwise and fixes the images
of a complex spanning family $`Z_j`$ in $`\mathfrak k`$.
Every compact Lie algebra element centralizing $`S`$ is the sum
$`X+iY`$ of two elements in the real span of the $`Z_j`$ each
centralizing $`S`$, with the second summand multiplied by $`i`$.

**Proof.** Decompose the given element into its real and imaginary
parts in the specified span. The centralizer contains the image
of the element and its conjugate. Their sum gives twice the first
part. Subtraction and division by $`i`$ give the second. $`\square`$
