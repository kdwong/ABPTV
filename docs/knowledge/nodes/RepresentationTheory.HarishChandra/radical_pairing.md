---
id: harish_chandra.radical_pairing
title: Nondegeneracy in the opposite nilradical
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_direction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.RadicalPairing
  declarations:
  - Langlands.HarishChandra.Parabolic.IsRegularDirection.pairing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nondegeneracy in the opposite nilradical

Let $`A,B`$ be opposite splittings and $`\eta`$ a regular direction.
Write $`j_-`$ for the inclusion of the second radical $`\mathfrak u`$.

**Proposition.** There is a bilinear form $`C`$ on $`\mathfrak u`$
with zero left kernel such that for every $`X,Y\in\mathfrak u`$
and every decomposition $`j_-Y=Y_P+Z`$ with $`Y_P\in\mathfrak p`$
and $`Z\in\mathfrak k`$, one has $`C(Y,X)=\eta([Z,j_-X])`$.

**Proof.** Use a linear choice of the compact part. A change of
choice lies in $`\mathfrak p\cap\mathfrak k`$, hence in the Levi,
and has zero pairing with $`\mathfrak u`$. If $`C(Y,-)=0`$ then
$`\eta([Y_P,j_-X])=0`$ for all $`X`$, since the form induced by $`\eta`$
vanishes on the second parabolic. It also vanishes on the first.
The first parabolic and the second radical span the whole Lie
algebra, hence $`Y_P`$ belongs to the stabilizer of $`\eta`$, the
Levi. Then $`Z`$ lies in the intersection of the second parabolic
and the compact algebra, hence in the Levi. Thus $`j_-Y`$ belongs
to the Levi and its radical, so $`Y=0`$. $`\square`$
