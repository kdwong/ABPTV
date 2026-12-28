---
id: harish_chandra.compact_powers
title: Independence of the inverse images of the Levi powers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.preimage_powers
- harish_chandra.evaluation_coinvariants
- harish_chandra.is_compact_family
- harish_chandra.jacquet_roots
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactPowers
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.radical_zero
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.levi_root
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.ordinary_powers
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.power_generators
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Independence of the inverse images of the Levi powers

**Proposition.** In the common compact realization let $`J`$ be
a set of Levi root vectors. Suppose the given minimal nilradical
$`\mathfrak u`$ is spanned by the parabolic radical directions and
the image of $`J`$. Write $`M=d(J)`$ for the corresponding operators
on the inducing representation. If $`q`$ is surjective, then

$$
 q^{-1}(M^j E)=\ker q+\mathfrak u_z^j V
$$

for all $`j`$ and $`z`$. In particular this sum is independent of $`z`$.
The next inverse image is generated modulo $`\ker q`$ by application
of the Levi root directions to this one at parameter zero.

**Proof.** Evaluation annihilates radical directions at every
parameter. The action on Levi root vectors is untwisted because
characters vanish on brackets. The powers may be computed using
either generating set. Apply [[node:harish_chandra.preimage_powers]]
with the Levi root directions as lifts. $`\square`$
