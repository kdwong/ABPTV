---
id: harish_chandra.induced_hermitian_duality
title: The Hermitian dual of normalized induction
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_twist
- harish_chandra.canonical_compact_family
- harish_chandra.conjugate_families
- harish_chandra.hermitian_transport
- harish_chandra.comparison_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InducedHermitianDuality
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.induced_hermitian_duality
---

# The Hermitian dual of normalized induction

**Theorem.** Let $`\mathfrak p`$ have Levi projection $`r`$ and a parabolic splitting of the complex algebraic pair. Assume the reductivity and real compact decomposition hypotheses of the canonical compact realization and conjugate equivalence theorems. Let $`E`$ be admissible and let $`D:F\to E^\vee`$ be a Hermitian duality on the inducing modules. Suppose the characters $`\nu,\eta`$ are invariant under the compact Levi and vanish on its Lie algebra. For every real parabolic direction $`Y`$ assume that $`rY`$ is real, the half-trace on $`\ker r`$ is real, and $`\overline{\eta(rY)}=-\nu(rY)`$. Then $`I_P(F,\eta)`$ is in Hermitian duality with $`I_P(E,\nu)`$.

**Proof.** Apply conjugate equivalence to the canonical compact realizations for $`(F,\eta)`$ and $`(E^\vee,-\nu)`$. The required identity on the parabolic holds by conjugate linearity of $`D`$ and reality of the half-trace. Compose with the algebraic isomorphism $`I_P(E^\vee,-\nu)\simeq I_P(E,\nu)^\vee`$ for admissible $`E`$. The transport lemma proves both invariance identities. $`\square`$
