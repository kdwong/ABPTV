---
id: harish_chandra.regular_forms
title: Uniform regularity from scalar equations with finite-dimensional errors
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_symbol
- harish_chandra.finite_defect
- harish_chandra.regular_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularForms
  declarations:
  - Langlands.HarishChandra.Parabolic.affineSymbol_linear
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.regular_forms
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform regularity from scalar equations with finite-dimensional errors

**Theorem.** Suppose $`\Phi(tx)=T\Phi(x)`$ with $`T`$ injective and
write $`\phi(v)`$ for $`\Phi`$ on constant sections. Assume the
compact realization and the orbit conditions of §10, and
$`\mathfrak g=\mathfrak b+\mathfrak k`$ as a sum of sets.
Let $`V=U'+S`$ with $`S`$ finite dimensional, $`\phi S=0`$.
Suppose for every $`Y\in\mathfrak b`$ that $`\phi L_Y V\subseteq T\phi V`$ and that for some scalar $`c_Y`$,
$`\phi L_Y+T\phi(D_Y-c_Y)`$ vanishes on $`U'`$.
Then a finite-dimensional $`F\subseteq\phi V`$ may be chosen
so that $`\phi V\subseteq R=\mathcal R_T(F)`$ and each indicated
expression has image in $`TR`$.

**Proof.** By [[node:harish_chandra.finite_defect]] we may choose
$`F`$ containing the values on the compact translates of one nonzero
vector, with the errors on the entire space belonging to $`TF`$.
The constant section through this vector is regular. Apply
[[node:harish_chandra.iwasawa_symbol]] and then
[[node:harish_chandra.regular_induction]]. $`\square`$
