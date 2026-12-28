---
id: unitary_shimura.normalized_coroot_form
title: The normalized coroot form and its even lattice
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses: []
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: The normalized form preceding Lemma 3.8 and equation (3.9), pp. 707–708
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedRootDatum
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanImage
  declarations:
  - Langlands.RealCoveringGroups.relativeRootLength
  - Langlands.RealCoveringGroups.normalizedWeightToCoweight
  - Langlands.RealCoveringGroups.normalizedCorootForm
  - Langlands.RealCoveringGroups.integralNormalizedCorootForm
  - Langlands.RealCoveringGroups.mem_range_associatedDualLatticeMap_iff
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The normalized coroot form and its even lattice

Let $`\Delta`$ be a finite crystallographic root system with rational root and
coroot spaces $`X`$ and $`Y`$ in perfect duality $`\langle\space,\space\rangle`$.
Write $`R^\vee`$ for the coroot lattice and
$`P=\lbrace x\in X:\langle x,R^\vee\rangle\subseteq\mathbb Z\rbrace`$ for the weight lattice.
Choose a root $`\beta`$. Normalize the invariant root form so that $`\beta`$
has squared length $`2`$, and let $`\Gamma:X\to Y`$ be the corresponding
isomorphism through the perfect pairing. For each root $`\alpha`$, let
$`r_\alpha`$ be the ratio of its squared length to that of $`\beta`$.
Assume that integers $`t_\alpha`$ satisfy $`t_\alpha r_\alpha=1`$.
Define $`B:Y\times Y\to\mathbb Q`$ by

$$
B(\Gamma x,y)=\langle x,y\rangle.
$$

**Proposition.** The form $`B`$ is symmetric and integral on $`R^\vee`$.
For every root $`\alpha`$ and every $`y\in R^\vee`$,

$$
B(\alpha^\vee,y)=t_\alpha\langle\alpha,y\rangle.
$$

Moreover,

$$
2\Gamma(P)\cap R^\vee
=\lbrace x\in R^\vee:B(x,y)\in2\mathbb Z\text{ for every }y\in R^\vee\rbrace.
$$

**Proof.** Symmetry follows from symmetry of the invariant root form.
The root-coroot identity gives
$`\Gamma(\alpha)=r_\alpha\alpha^\vee`$, hence
$`\Gamma(t_\alpha\alpha)=\alpha^\vee`$. Substitution into the definition
of $`B`$ proves the displayed evaluation formula. Crystallographicity
implies $`\langle\alpha,y\rangle\in\mathbb Z`$ for $`y\in R^\vee`$.
Since the coroots generate $`R^\vee`$, bilinearity proves integrality.

For $`x\in R^\vee`$, put $`\lambda=\Gamma^{-1}(x/2)`$. For every
$`y\in R^\vee`$ one has

$$
\langle\lambda,y\rangle=B(x,y)/2.
$$

Thus $`\lambda\in P`$ if and only if $`B(x,y)`$ is even for every
$`y\in R^\vee`$. Since $`2\Gamma(\lambda)=x`$, this is the asserted
lattice equality. $`\square`$
