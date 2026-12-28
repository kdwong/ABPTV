---
id: harish_chandra.restricted_laplacian
title: The compact Casimir on a finite stable subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_differentiation
- harish_chandra.compact_form
- harish_chandra.finite_spectral_forms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.RestrictedLaplacian
  declarations:
  - Langlands.HarishChandra.Casimir.laplacian_submodule
  - Langlands.HarishChandra.Casimir.IsCompactForm.real_eigenvector
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact Casimir on a finite stable subspace

**Lemma.** For a finite-dimensional compact submodule $`U`$ of an algebraic pair module the inclusion intertwines the real negative sum of squares of the compact differentials on $`U`$ with the complex negative sum of squares of the corresponding ambient Lie actions.

**Proof.** The inclusion intertwines the individual operators by compact differentiation. Apply the identity twice and sum, with a negative sign. $`\square`$

**Proposition.** Under the compact form conditions every nonzero finite-dimensional compact submodule contains a nonzero eigenvector for the compact Casimir with real eigenvalue.

**Proof.** Take a real form on $`U`$ nonzero on some vector and apply the finite spectral expansion. At least one eigenvalue occurs. The eigenvalue occurs on $`U`$ by duality and hence on the ambient space by the lemma. $`\square`$
