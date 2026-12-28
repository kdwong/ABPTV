---
id: harish_chandra.transverse_parameters
title: Generic equivalence on every transverse affine line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_along
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.TransverseParameters
  declarations:
  - Langlands.HarishChandra.generic_transverse
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic equivalence on every transverse affine line

**Lemma.** Let $`L`$ be a linear form on a complex vector space. Suppose that every affine line of direction $`w`$ with $`L(w)=1`$ meets the complement of a set $`S`$ in at most countably many parameter values. The same holds for each direction $`v`$ with $`L(v)\ne0`$.

**Proof.** Write $`w=L(v)^{-1}v`$. The change of parameter $`z\mapsto L(v)z`$ is bijective. $`\square`$
