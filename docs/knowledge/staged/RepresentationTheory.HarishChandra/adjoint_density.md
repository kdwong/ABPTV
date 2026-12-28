---
id: harish_chandra.adjoint_density
title: Fixed vectors in a rational representation
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.AdjointDensity
  declarations:
  - Langlands.HarishChandra.fixed_of_dense
---

# Fixed vectors in a rational representation

**Lemma.** A vector in a rational representation of a complex
affine group is fixed by the group if it is fixed by every
element of a Zariski dense subset.

**Proof.** For every linear functional the coefficient of the
vector is a regular function. Subtract the constant given by the
value at the identity. The resulting function vanishes on the
dense subset and hence on the group. Linear functionals separate
vectors. $`\square`$
