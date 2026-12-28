---
id: harish_chandra.conjugate_equivalence
title: Canonical identification with induction from the conjugate parabolic
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_conjugation
- harish_chandra.compact_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateEquivalence
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.conjugate_equiv
---

# Canonical identification with induction from the conjugate parabolic

**Theorem.** For a compact realization $`(V,\rho,\sigma_z,q)`$ of normalized induction from $`P`$ and $`k\in K`$ there is a unique isomorphism $`a_k`$ from the representation at $`z`$ to algebraic normalized induction from $`kPk^{-1}`$ with transported inducing action such that

$$
 (a_kv)(1)=q(\rho(k^{-1})v).
$$

**Proof.** Apply the equivalence between compact and algebraic induction to the conjugated evaluation of the preceding theorem. Any two such maps agree after evaluation on every compact translate of every vector by equivariance. Separation by the compact translates of evaluation proves equality. $`\square`$
