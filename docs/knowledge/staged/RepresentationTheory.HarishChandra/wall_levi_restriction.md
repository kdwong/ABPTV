---
id: harish_chandra.wall_levi_restriction
title: Restriction of the parameters of a wall Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_levi
- harish_chandra.wall_direction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallLeviRestriction
  declarations:
  - Langlands.HarishChandra.Parabolic.WallLevi.on_subspace
---

# Restriction of the parameters of a wall Levi

**Lemma.** Suppose a wall Levi for the two splittings $`A,B`$
is given with parameter map $`D:\Omega\to\mathfrak m`$ and
linear form $`\alpha`$. For every complex subspace $`S`$ of
$`\mathrm{im}D`$ there is a linear form $`\beta`$ on $`S`$
for which the same splittings have a wall Levi with parameter
map $`S\hookrightarrow\mathfrak m`$ and parameter form $`\beta`$.
The image of the larger compact group is unchanged.

**Proof.** Choose a linear section to the surjection
$`\Omega\to\mathrm{im}D`$ and restrict it to $`S`$.
Write $`s`$ for the restriction and put $`\beta=\alpha\circ s`$.
The centrality and fixed vector equations for $`X\in S`$ are
the original equations at $`s(X)`$, since $`Ds(X)=X`$.
The remaining conditions are independent of the parameter
map. Retain the same pair embeddings, splittings and transverse
element. $`\square`$
