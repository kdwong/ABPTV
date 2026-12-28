---
id: harish_chandra.nonzero_coinvariants
title: Nonvanishing of the ordinary minimal coinvariants
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_tests
- harish_chandra.filtration_absorption
- harish_chandra.moment_vanishing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.NonzeroCoinvariants
  declarations:
  - Langlands.HarishChandra.Osborne.HasGoodFiltration.nonzero_coinvariants
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonvanishing of the ordinary minimal coinvariants

**Theorem.** Let $`V\ne0`$ be an algebraic $`(\mathfrak g,K)`$-module
admitting the good filtration for $`i:\mathfrak u\to\mathfrak g`$.
Suppose that $`i(\mathfrak u)`$ is spanned by elements $`X`$
for which one can choose $`Y`$ and an integer $`n>0`$ satisfying

$$
 X+Y\in\mathfrak k,\qquad [H,X]=nX,\qquad [H,Y]=-nY
$$

for one fixed $`H\in\mathfrak g`$. Then $`V/\mathfrak uV\ne0`$.

**Proof.** If $`\mathfrak u V=V`$, choose $`v\ne0`$ and take
the finite spaces $`L,F`$ of the filtration lemma and a compact
test space $`R`$ separating $`v`$ from zero. The spanning hypothesis
gives $`F\subseteq\sum_X XL`$. Apply the moment vanishing
proposition with $`A=\sigma(H)`$, $`B=\sigma(X)`$,
$`C=\sigma(Y)`$. Its assumptions hold because $`YL\subseteq F`$
and $`X+Y`$ belongs to the compact Lie algebra. Thus all
the forms in $`R`$ vanish at $`v`$, a contradiction. $`\square`$
