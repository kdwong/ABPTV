---
id: harish_chandra.generic_evaluation
title: Generic separation of the evaluation slope
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.normalize_relative
- harish_chandra.evaluation_slope
- harish_chandra.finite_coinvariants
- harish_chandra.factor_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericEvaluation
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.generic_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generic separation of the evaluation slope

**Theorem.** Consider an affine compact family induced from an irreducible admissible Levi module with the coordinate generation and quadratic Levi identities. Let $`D\subset\mathbb C^\times`$ be a set on which the induction is finitely generated over the enveloping algebra of a fixed minimal nilpotent Lie algebra $`\mathfrak u`$ as in the normalization lemma. Suppose evaluation annihilates the radical. Let $`\mathfrak b\subseteq\mathfrak p`$ be a set normalizing $`\mathfrak u`$ whose sum with the compact algebra is the ambient algebra. Fix a function $`c`$ on $`\mathfrak b`$. Suppose that for every $`z\in D`$ there is a form on the induction which annihilates the radical applied to the whole space, is nonzero on the evaluation kernel $`U`$, vanishes on $`\mathfrak u U`$, and on $`U`$ is an eigenform for all $`Y\in\mathfrak b`$ with eigenvalue $`c(Y)+z\eta(Y)`$. Then $`D`$ is countable.

**Proof.** If $`D`$ were uncountable, the Artin–Rees lemma and countability of the positive integers would give an uncountable subset on which a common order $`j+1`$ suffices to annihilate $`U\cap\mathfrak u^{j+1} V`$. The inverse image $`B_{j+1}`$ of the corresponding Levi power has finite codimension since the quotient by $`\mathfrak u^{j+1}V`$ at any one of these parameters is finite dimensional. Choose a finite-dimensional complement $`S`$. Normalize the forms on $`B_{j+1}`$ using the preceding lemma. The lifted Levi root directions applied at zero to $`B_j`$, together with $`U`$ and $`S`$, span the compact realization. The countability theorem at the evaluation slope gives the desired contradiction. $`\square`$
