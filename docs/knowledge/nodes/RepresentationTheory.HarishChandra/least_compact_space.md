---
id: harish_chandra.least_compact_space
title: A compact submodule of least Casimir eigenvalue
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.restricted_laplacian
- harish_chandra.orthogonal_casimir
- harish_chandra.sublevel_minimum
- harish_chandra.compact_enlargement
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.LeastCompactSpace
  declarations:
  - Langlands.HarishChandra.Casimir.IsCompactForm.least_space
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A compact submodule of least Casimir eigenvalue

**Proposition.** Assume the compact form conditions. Let $`V`$ be an algebraic pair module with finite-dimensional compact Casimir sublevels. For each nonzero pair submodule $`S\subseteq V`$ there is a nonzero finite-dimensional compact submodule $`W\subseteq S`$ on which the compact Casimir is scalar of real eigenvalue $`c`$. Every real eigenvalue occurring on $`S`$ is at least $`c`$.

**Proof.** Enlarge a nonzero line in $`S`$ to a finite compact submodule and use the real eigenvector lemma. Choose a least real eigenvalue by the sublevel minimum lemma. Its eigenspace in $`S`$ is compact stable by equivariance of the Casimir, and finite dimensional since it lies in the corresponding sublevel. $`\square`$
