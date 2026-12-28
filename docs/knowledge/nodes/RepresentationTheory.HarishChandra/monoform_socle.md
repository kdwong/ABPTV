---
id: harish_chandra.monoform_socle
title: The socle of a monoform module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.monoform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.MonoformSocle
  declarations:
  - Langlands.HarishChandra.IsMonoform.comp_surjective
  - Langlands.HarishChandra.IsMonoform.least
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The socle of a monoform module

**Proposition.** Restricting a monoform module by a surjective
monoid homomorphism preserves monoformness. Each simple submodule
$`S`$ of a monoform module $`D`$ is contained in every nonzero
submodule of $`D`$.

**Proof.** Surjectivity leaves the stable subspaces of $`D\oplus D`$
unchanged, so the first assertion follows from the graph criterion.
Let $`B`$ be a nonzero submodule. If $`S\cap B=0`$ then projection
onto $`S`$ gives a nonzero morphism $`S+B\to D`$ with kernel $`B`$,
contradicting monoformness. Thus $`S\cap B\ne0`$, and simplicity gives
$`S\subset B`$. $`\square`$
