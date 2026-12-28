---
id: harish_chandra.cartan_critical
title: Commutation at a critical point of the Killing form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.derived_killing
- harish_chandra.orbit_maximum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanCritical
  declarations:
  - Langlands.HarishChandra.Jacquet.cartan_critical
  - Langlands.HarishChandra.Jacquet.CompactRealForm.commuting_maximum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Commutation at a critical point of the Killing form

**Proposition.** Let $`\mathfrak g`$ be reductive and
$`\mathfrak g=\mathfrak k+\mathfrak p`$ an orthogonal sum for
the Killing form $`\kappa`$, with $`[\mathfrak p,\mathfrak p] \subseteq\mathfrak k`$. Assume the $`Z_j`$ span $`\mathfrak k`$.
For $`H,y\in\mathfrak p`$ suppose
$`\kappa(H,[Z_j,y])=0`$ for all $`j`$. Then $`[y,H]=0`$.

Suppose $`y=\mathrm{Ad}(k^{-1})a`$ belongs to $`\mathfrak p`$
and $`\kappa(H,[Z_j,y])`$ is real for all $`k`$ in the compact real
form and all $`j`$. The maximum of
$`\mathrm{Re}\kappa(H,\mathrm{Ad}(k^{-1})a)`$ is
attained at an element commuting with $`H`$.

**Proof.** By invariance $`\kappa(Z_j,[y,H])=\kappa(H,[Z_j,y])`$.
The bracket is compact and hence orthogonal to $`\mathfrak p`$.
It belongs to the derived ideal and is orthogonal to all of
$`\mathfrak g`$, so vanishes by
[[node:harish_chandra.derived_killing]]. The last assertion follows
from [[node:harish_chandra.orbit_maximum]] and the reality condition.
$`\square`$
