---
id: harish_chandra.osborne_filtration
title: The degree filtration modulo the nilradical
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneFiltration
  declarations:
  - Langlands.HarishChandra.Osborne.filtration
  - Langlands.HarishChandra.Osborne.lower
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The degree filtration modulo the nilradical

**Definition.** Let $`\sigma`$ be an action of a complex Lie algebra $`\mathfrak g`$ on a vector space $`V`$. Let $`i:\mathfrak u\to\mathfrak g`$ be a Lie algebra homomorphism and $`W`$ a subspace of $`V`$. Write $`\mathfrak g L`$ for the sum of the images of a subspace $`L`$ under all $`\sigma(X)`$, and use $`\mathfrak u L`$ for the corresponding sum using $`\sigma\circ i`$. Define

$$
 F_0=W,\qquad F_{n+1}=F_n+\mathfrak g F_n,\qquad
 R_0=0,\qquad R_{n+1}=F_n+\mathfrak u F_n .
$$

The quotient $`F_n/R_n`$ is the degree $`n`$ part of the associated graded space modulo the action of the symbols of $`\mathfrak u`$.
