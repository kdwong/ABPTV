---
id: unitary_shimura.weyl_exponent
title: Strict decrease of the parameter on a nonidentity Bruhat cell
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.positive_parameter
- unitary_shimura.standard_factorization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylExponent
  declarations:
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.weyl_strict
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.weyl_preserves_levi_positivity
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.jacquet_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Strict decrease of the parameter on a nonidentity Bruhat cell

**Proposition.** Fix a reduced crystallographic root system with positive
system $`\Sigma^+`$, simple roots $`\Delta`$ and $`J\subset\Delta`$.
Suppose $`\xi`$ vanishes on the simple coroots of $`J`$ and is strictly
positive on the others. Let $`a`$ be nonnegative on positive roots and
strictly positive on $`\Delta\setminus J`$. Let $`w`$ be a Weyl group
element whose inversion set contains no root with coroot in the span
of $`J^\vee`$. Then $`w`$ preserves positivity on $`J`$, and

$$
  (w\xi)(a)<\xi(a)\quad\text{if }w\ne1.
$$

**Proof.** The first assertion follows from the inversion condition.
Read a reduced expression from right to left. When $`s_i`$ is applied
to the parameter $`v\xi`$ after the suffix $`v`$, the decrease is
$`\alpha_i(a)\langle\xi,v^{-1}\alpha_i^\vee\rangle`$. The second factor
is strictly positive by
[[node:unitary_shimura.positive_parameter|positivity on inversions]].
The first factor is nonnegative, and is strictly positive for the
rightmost reflection, since its root is itself an inversion. $`\square`$

**Corollary.** If $`\theta`$ is a nonnegative linear combination of the
roots in $`J`$ and $`d\ge0`$, then

$$
  (w\xi)(a)-\xi(a)-(w\theta)(a)-d<0
$$

unless $`w=1`$ and $`d=0`$.

**Proof.** Each $`w\alpha`$ with $`\alpha\in J`$ is positive. Subtract the
two nonnegative terms and apply the proposition. $`\square`$
