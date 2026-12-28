---
id: harish_chandra.hermitian_twist
title: Hermitian duality and the normalized infinitesimal character
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_duality
- harish_chandra.dual_evaluation
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianTwist
  declarations:
  - Langlands.HarishChandra.IsHermitianDuality.compact_action
  - Langlands.HarishChandra.IsHermitianDuality.lie_action
  - Langlands.HarishChandra.IsHermitianDuality.twisted_action
---

# Hermitian duality and the normalized infinitesimal character

**Lemma.** Let $`D:F\to E^\vee`$ be a Hermitian duality of Levi modules. Then $`D`$ intertwines the real compact subgroup and real infinitesimal actions with the contragredient actions. Let $`r:\mathfrak p\to\mathfrak l`$ be the Levi projection and $`\rho(X)=\tfrac12\mathrm{tr}(\mathrm{ad}(X)|_{\ker r})`$. Suppose that $`rX`$ is real, $`\rho(X)`$ is real and $`\overline{\eta(rX)}=-\nu(rX)`$. Then $`D`$ intertwines the normalized action of $`X`$ on $`F`$ at $`\eta`$ with the normalized action on $`E^\vee`$ at $`-\nu`$.

**Proof.** In compact invariance replace the second variable by its translate by the inverse. Infinitesimal invariance is precisely the identity with the negative transpose. The scalar term transforms by conjugate linearity into $`-\nu(rX)+\rho(X)`$. $`\square`$
