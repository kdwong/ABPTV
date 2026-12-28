---
id: harish_chandra.weak_levi_value
title: Reconstruction from scalar limits at the identity against the finite Levi dual
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_separation
- harish_chandra.weak_values
- harish_chandra.normalize_along
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeakLeviValue
  declarations:
  - Langlands.HarishChandra.separates_levi_values
  - Langlands.HarishChandra.IsRegularAlong.weak_levi_value
---

# Reconstruction from scalar limits at the identity against the finite Levi dual

**Lemma.** Let $`q:W\to E`$ be the evaluation of a compact realization, whose compact translates separate points. Let $`E^\vee`$ denote the finite contragredient of the Levi module. A compact intertwiner $`T:V\to W`$ is determined by the values $`\lambda(q(Tv))`$ for all $`v\in V`$ and $`\lambda\in E^\vee`$.

**Proof.** If these numbers vanish, separation by the finite dual gives $`q(Tv)=0`$ for every $`v`$. Replacing $`v`$ by a compact translate and using equivariance gives $`Tv=0`$. Apply this observation to the difference of two maps. $`\square`$

**Theorem.** Assume the generic simplicity and approach conditions of the proposition on weak values. Let $`T`$ be a nonzero regular map at the parameter of interest. Suppose that the scalar limits $`L(v,\lambda)`$ exist for the tests $`\lambda q`$ on an approaching family of intertwiners, with at least one limit nonzero. There is a unique intertwiner $`B`$ whose values $`\lambda(q(Bv))`$ equal the given limits. This operator is nonzero and regular.

**Proof.** The lemma supplies a coefficient detecting $`T`$. The proposition on weak values identifies all the limits with the coefficients of a single scalar multiple of $`T`$. This multiple is regular and nonzero, and the lemma gives uniqueness. $`\square`$
