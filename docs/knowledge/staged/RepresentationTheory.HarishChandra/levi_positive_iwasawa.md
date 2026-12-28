---
id: harish_chandra.levi_positive_iwasawa
title: Induced integral Iwasawa grading on a standard Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_preimage
- harish_chandra.positive_iwasawa
- harish_chandra.levi_positive_projection
- harish_chandra.restrict_cartan
- harish_chandra.regular_parabolic
- harish_chandra.graded_semisimple
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviPositiveIwasawa
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.levi_positive_iwasawa
---

# Induced integral Iwasawa grading on a standard Levi

**Theorem.** Let $`A,\bar A`$ be opposite parabolic splittings with Levi inclusion $`e`$ and grading $`a`$. Suppose that $`\theta`$ fixes precisely the compact algebra and negates $`e(a)`$ and $`eD(V)`$, where $`D`$ is an abelian split family in $`\mathfrak l`$ with simultaneous real weights. Put $`S=\mathrm{span}_{\mathbb C}D(V)`$. Let $`T\in S`$ and assume

$$
 \mathfrak g=e(S)+\mathfrak n_{eT}+\mathfrak k,
 \qquad
 \mathfrak n_{eT}=\mathfrak n_A+e(\mathrm{span}_{\mathbb C}N).
$$

Assume the positive eigenvalues of $`\mathrm{ad}(eT)`$ are integers and that the compact Levi group fixes the $`\theta`$-negative part of the Levi centre. Then $`\mathrm{span}_{\mathbb C}N`$ is a Lie subalgebra of the Levi, is normalized by $`S`$, and with $`S`$ and $`T`$ admits the finite paired directions of the Iwasawa conditions.

**Proof.** The Cartan involution preserves the centralizer of $`e(a)`$, hence restricts to the Levi. The compact intersection condition identifies its fixed algebra. Since $`T`$ acts semisimply on $`\mathfrak l`$, the preimage theorem and the intersection identity give $`\mathfrak n_T=\mathrm{span}_{\mathbb C}N`$. The positive part is a Lie subalgebra by addition of weights. Every positive eigenvalue in the Levi occurs in the ambient algebra. Project the Iwasawa sum onto $`\mathfrak l`$ and apply the integral grading theorem there. $`\square`$
