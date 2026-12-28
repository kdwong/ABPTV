---
id: harish_chandra.unitary_hermitian_duality
title: The Hermitian duality of a unitarizable irreducible module
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_duality
- harish_chandra.hermitian_dual
- harish_chandra.real_directions_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitaryHermitianDuality
  declarations:
  - Langlands.HarishChandra.unitary_hermitian_duality
---

# The Hermitian duality of a unitarizable irreducible module

**Proposition.** Let $`E`$ be an irreducible unitarizable Harish-Chandra module for a complexified Lie algebra and a compact real form whose points are Zariski dense. There is a Hermitian duality from $`E`$ to itself which is positive on the diagonal away from zero.

**Proof.** Fix a positive invariant Hermitian form $`B`$. Its first variable determines a conjugate-linear map into the restricted dual. This map is onto by the irreducible contragredient theorem applied to $`B`$, since the real Lie algebra spans the complexification. Its kernel is zero by positivity. Both invariance identities are inherited from $`B`$. $`\square`$
