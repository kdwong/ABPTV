---
id: harish_chandra.compact_detection
title: Detection of pair submodules by one compact spectral subspace
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.least_space_bound
- harish_chandra.least_compact_space
- harish_chandra.compact_enlargement
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CompactDetection
  declarations:
  - Langlands.HarishChandra.Casimir.IsCompactForm.detect
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Detection of pair submodules by one compact spectral subspace

**Theorem.** Suppose the compact form conditions and the adapted brackets hold for an algebraic pair module $`V`$. Assume each compact Casimir sublevel is finite dimensional. Suppose a finite family of real forms $`q_m`$ has compact translates separating the points of $`V`$ and satisfies

$$
 q_m(X_i v)-q_m(Z_i v)=\sum_l e_{iml}q_l(v)
$$

for fixed real coefficients. Then some compact Casimir sublevel meets every nonzero pair submodule of $`V`$ nontrivially.

**Proof.** Choose uniform row bounds on the finite arrays of structure constants and the coefficients $`e_{iml}`$. For each nonzero submodule choose a nonzero finite compact eigenspace of least eigenvalue $`c`$ and enlarge it within that submodule to a finite compact submodule containing its translates by the $`X_i`$. If $`c\ge1`$ use the bound for finite evaluation. The larger of this bound and one works simultaneously for all nonzero submodules. $`\square`$
