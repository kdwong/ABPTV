---
id: harish_chandra.orbit_maximum
title: A critical compact translate
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_directions
- harish_chandra.compact_real_form
- harish_chandra.inverse_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.OrbitMaximum
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.orbit_maximum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A critical compact translate

**Lemma.** Let $L$ be a compact real form with tangent directions
$Z_j$ as in [[node:harish_chandra.compact_real_form]]. For every
$a\in\mathfrak g$ and $q\in\mathfrak g^*$ the real part of
$q(\operatorname{Ad}(k^{-1})a)$ attains its maximum on $L$.
For $y=\operatorname{Ad}(k^{-1})a$ at such a point,
$\operatorname{Re}q([Z_j,y])=0$ for every $j$.

**Proof.** The function is the real part of a regular coefficient
of the adjoint representation restricted to a compact real form.
Compactness gives a maximum. Along each of the indicated real
curves through it the derivative is zero. By
[[node:harish_chandra.inverse_differential]] this derivative is
$-\operatorname{Re}q([Z_j,y])$. $\square$
