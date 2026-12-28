---
id: harish_chandra.projected_signs
title: Signs of the restricted adjoint action after projection
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_projection
- harish_chandra.jacquet_roots
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ProjectedSigns
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.projected_signs
---

# Signs of the restricted adjoint action after projection

**Lemma.** Let $`P,\bar P`$ be opposite with Levi algebra
$`\mathfrak l`$, and let $`H\in\mathfrak l`$. Let the span of $`N`$ in
$`\mathfrak l`$ be contained in a space spanned in the ambient
algebra by eigenvectors of $`\mathrm{ad}H`$ with positive
real eigenvalues. Suppose the analogous inclusion holds for
$`M`$ and $`-H`$. Then the span of $`N`$ in $`\mathfrak l`$ is contained
in the positive spectral subspace of $`\mathrm{ad}H`$ on
$`\mathfrak l`$, and the span of $`M`$ in the negative one.

**Proof.** Project along the two parabolic radicals. The projection
restricts to the identity on $`\mathfrak l`$ and intertwines its
adjoint action. Each projected eigenvector is therefore either
zero or an eigenvector of the same eigenvalue. $`\square`$
