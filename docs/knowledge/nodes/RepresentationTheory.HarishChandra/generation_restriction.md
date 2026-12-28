---
id: harish_chandra.generation_restriction
title: Generation over a Lie subalgebra implies generation over the ambient algebra
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.GenerationRestriction
  declarations:
  - Langlands.HarishChandra.finite_generation_of_restriction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generation over a Lie subalgebra implies generation over the ambient algebra

**Lemma.** If a module for a complex Lie algebra $`\mathfrak g`$ is finitely generated on restriction along a homomorphism $`\mathfrak u\to\mathfrak g`$, it is finitely generated over $`U(\mathfrak g)`$.

**Proof.** Any $`\mathfrak g`$-stable subspace containing the given generators is $`\mathfrak u`$-stable, hence contains the entire module. $`\square`$
