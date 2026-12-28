---
id: harish_chandra.comparison_ideal
title: Comparison of invariant subspaces in two generically equivalent families
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.operator_ideal
- harish_chandra.polynomial_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ComparisonIdeal
  declarations:
  - Langlands.HarishChandra.comparisonIdeal
  - Langlands.HarishChandra.comparison_ideal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Comparison of invariant subspaces in two generically equivalent families

**Definition.** Let $`\pi_z,\tau_z`$ be representations of the same monoid on $`V`$, $`R\subseteq\mathbb C^\Omega`$ a complex function algebra, and $`e_z:\pi_z\to\tau_z`$ isomorphisms for $`z\in S`$. Fix $`x\in\Omega`$ and a subrepresentation $`W`$ of $`\tau_x`$. Consider the space $`I`$ of endomorphisms $`A(x)`$ preserving each $`\pi_x`$-subrepresentation, where $`A,B`$ preserve sections with coefficients in $`R`$ and satisfy

$$
 e_zA(z)=B(z)e_z\quad(z\in S),\qquad B(x)V\subseteq W.
$$

**Lemma.** If all the representing operators in both families preserve sections, then $`I`$ satisfies the operator ideal conditions.

**Proof.** For sums, scalar multiples and products take the same operations on the paired families. Left multiplication by $`\tau_x(m)`$ preserves the image condition since $`W`$ is invariant. For right multiplication this follows from $`B(x)V\subseteq W`$. The corresponding statements for the first family follow from the definition of a subrepresentation. $`\square`$
