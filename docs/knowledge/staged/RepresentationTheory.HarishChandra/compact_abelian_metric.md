---
id: harish_chandra.compact_abelian_metric
title: A compact invariant positive form on the abelianization
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_dual_metric
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactAbelianMetric
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.abelian_metric
---

# A compact invariant positive form on the abelianization

**Lemma.** Let $`\mathfrak g`$ be the complex Lie algebra of a Harish-Chandra pair and let $`K_0`$ be a compact real form of its compact group. There is a $`K_0`$-invariant positive semidefinite real symmetric bilinear form $`C`$ on the underlying real space of $`\mathfrak g`$ with null space exactly $`[\mathfrak g,\mathfrak g]`$.

**Proof.** Let $`\pi`$ be the quotient map onto the abelianization, and choose coordinates $`f_j`$ on the underlying real quotient. Put

$$
 C(X,Y)=\int_{K_0}\sum_j
 f_j(\pi\mathrm{Ad}(k)X) f_j(\pi\mathrm{Ad}(k)Y)\thinspace dk
$$

for Haar probability measure. The integrand is continuous and the resulting form is invariant under $`K_0`$ by right invariance of Haar measure. The derived ideal is stable and is annihilated by $`\pi`$, so the form vanishes on this ideal in the first argument. If $`\pi X\ne0`$, the integrand for $`C(X,X)`$ is nonnegative and strictly positive at the identity. Thus $`C(X,X)>0`$. $`\square`$
