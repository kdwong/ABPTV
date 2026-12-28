---
id: harish_chandra.real_complement_basis
title: A real basis of a complement with prescribed lifts
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.real_spanning_vectors
- harish_chandra.real_linear_sum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealComplementBasis
  declarations:
  - Langlands.HarishChandra.real_complement_basis
---

# A real basis of a complement with prescribed lifts

**Theorem.** Let $`\sigma`$ be a conjugate-linear involution of $`V`$, let
$`b:W\to V`$ be injective and complex linear with $`W`$ finite-dimensional,
and let $`U`$ be a $`\sigma`$-stable complement to $`bW`$. Let $`Z_j`$ be a
finite spanning family of $`W`$ with $`\sigma(bZ_j)=bZ_j`$. Suppose $`T`$ is
a union of $`\sigma`$-stable subspaces, or more generally satisfies the
hypothesis of [[node:harish_chandra.real_spanning_vectors|the fixed vector lemma]],
and $`U+\langle T\rangle_{\mathbb C}=V`$. Then there is a basis $`Y_i`$
of $`W`$ in the real span of the $`Z_j`$ and there are fixed vectors
$`X_i\in T`$ such that $`X_i+bY_i\in U`$.

**Proof.** By the fixed vector lemma one may restrict to fixed $`X\in T`$.
Write $`X=u+\sum_j c_j bZ_j`$ with $`u\in U`$. Take real parts using
$`\sigma`$. Then $`Y=-\sum_j\mathrm{Re}(c_j)Z_j`$ satisfies
$`X+bY\in U`$. The images of these $`Y`$ span the quotient $`V/U`$, since
the images of the corresponding $`X`$ span it. The map $`W\to V/U`$ is
an isomorphism by the direct sum and injectivity. Choose a basis from
the resulting spanning family. $`\square`$
