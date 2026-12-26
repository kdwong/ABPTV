---
id: unitary_shimura.classified_long_root_families
title: Self-centralizing all-long families from the original Cartan type
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - root_data.standard_type_coordinates
  - unitary_shimura.standard_long_root_families
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassifiedLongRootFamilies
  declarations:
    - Langlands.RealCoveringGroups.exists_selfCentralizing_maximal_family_of_classified_type
verification: {}
---

# Self-centralizing all-long families from the original Cartan type

Let $`L`$ be a finite-dimensional real Lie algebra with nondegenerate
Killing form. Let $`\mathfrak a`$ be a splitting Cartan, negated by
the original involution $`\theta`$, and retain the original nonzero
normalized root homomorphisms $`\phi_\alpha`$.

**Proposition.** Suppose that the original Cartan type is $`B_{2m}`$,
with $`m\geq1`$, or $`C_n`$, with $`n\geq1`$, or $`F_4`$.
There is a strongly orthogonal family $`S`$ of long original split roots
with zero common root kernel such that

$$
\lbrace X\in L^\theta:[Z_\alpha,X]=0\text{ for all }\alpha\in S\rbrace
=\mathrm{span}_{\mathbb R}\lbrace Z_\alpha:\alpha\in S\rbrace.
$$

**Proof.** The original Cartan type gives the corresponding standard
coordinate root set and orthogonal coordinates of common positive length
for the original canonical root form. In even type $`B`$, take the
two signed pairs on each pair of coordinate axes; in type $`C`$, take
the long double coordinate vectors; in type $`F_4`$, take the four
long signed pairs on two pairs of axes. The existing standard-family
construction proves strong orthogonality, maximal length, vanishing common
root kernel and the stated self-centralizing identity for the same
original normalized generators. $`\square`$
