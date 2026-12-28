---
id: harish_chandra.regular_orbits
title: Inverse translation of a regular vector function
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_functions
- harish_chandra.tensor_dual
- harish_chandra.regular_vectors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularOrbits
  declarations:
  - Langlands.HarishChandra.regularFunctions.inverse_translate
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Inverse translation of a regular vector function

**Lemma.** For a rational representation $`\rho`$ of an affine
algebraic group $`K`$ on $`V`$, if $`F:K\to V`$ is regular, so is
$`k\mapsto\rho(k^{-1})F(k)`$.

**Proof.** Write $`F`$ as a finite sum of scalar regular functions
times fixed vectors. The inverse translates of any fixed vector
lie in a finite dimensional subspace. Their coefficients are
regular by the antipode identity. Products with regular functions
and finite sums preserve regularity. $`\square`$
