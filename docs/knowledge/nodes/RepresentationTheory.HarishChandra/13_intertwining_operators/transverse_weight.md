---
id: unitary_shimura.transverse_weight
title: The grading of transverse derivatives in one cell
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.inverse_commutator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.TransverseWeight
  declarations:
  - Langlands.RealCoveringGroups.Bruhat.transverse_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The grading of transverse derivatives in one cell

**Lemma.** Fix a Weyl element $`w`$ and a grading $`\ell`$. Let $`u`$ be a word in an associative complex algebra in factors $`Y`$ satisfying

$$
 [h,Y]=-r\ell(\alpha)Y,\qquad
 \alpha>0,\quad w^{-1}\alpha>0,\quad w^{-1}\alpha\notin\mathbb R J,
$$

where $`r`$ is a positive integer and $`J`$ is the set of Levi simple roots. There are $`b_\alpha\in\mathbb N`$, supported on positive roots, such that

$$
 [h,u]=-\Big(\sum_\alpha b_\alpha\ell(\alpha)\Big)u .
$$

For $`w=1`$ and a nonempty word, some $`b_\alpha>0`$ has $`\alpha`$ outside the Levi.

**Proof.** Take all coefficients zero for the empty word. On adjoining $`Y`$ on the left add $`r`$ to the coefficient of $`\alpha`$. Apply the product rule for the commutator. When $`w=1`$, this last coefficient is positive and its root is outside the Levi. $`\square`$
