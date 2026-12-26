---
id: unitary_shimura.highest_weight_tested_root_negation
title: Negation of the original tested coroots
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_tested_roots
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightTestedRootNegation
  declarations:
    - Langlands.RealCoveringGroups.exists_opposite_mem_levelRootSet
    - Langlands.RealCoveringGroups.neg_mem_levelCorootSet
verification: {}
---

# Negation of the original tested coroots

Let $`L`$ be a finite-dimensional complex Lie algebra with nondegenerate
Killing form, let $`\mathfrak h`$ be a Cartan subalgebra, and let
$`\Theta`$ be a Lie algebra automorphism normalizing $`\mathfrak h`$.
Use the original imaginary-root predicates and componentwise tested root
and coroot sets.

**Proposition.** If $`\Theta`$ acts by $`\varepsilon\in\lbrace1,-1\rbrace`$
on $`L_\alpha`$, it acts by the same scalar on $`L_{-\alpha}`$.
Consequently the original tested root set contains $`-\alpha`$ whenever
it contains $`\alpha`$, and the tested coroot set is stable under negation.

**Proof.** A nonzero vector in $`L_\alpha`$ with the stated scalar action
shows that $`\alpha\circ\Theta=\alpha`$ on $`\mathfrak h`$. Hence
$`\Theta`$ preserves the opposite root space. Choose an
$`\mathfrak{sl}_2`$-triple $`(H,E,F)`$ with
$`E\in L_\alpha`$, $`F\in L_{-\alpha}`$. The Killing pairing
$`B(E,F)`$ is nonzero, since the bracket formula would otherwise give
$`H=0`$. The opposite root space is one-dimensional, so
$`\Theta F=cF`$. Invariance of the Killing form gives
$`\varepsilon c B(E,F)=B(E,F)`$. Thus
$`c=\varepsilon^{-1}=\varepsilon`$.

Opposite roots are simultaneously imaginary, have equal lengths, and
have the same compact or noncompact sign. Every defining alternative
in the original tested root set is therefore preserved. Finally,
$`(-\alpha)^\vee=-\alpha^\vee`$, which proves the assertion for
the original coroot set. $`\square`$
