---
id: unitary_shimura.positive_parameter
title: Strict positivity outside the Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.standard_factorization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PositiveParameter
  declarations:
  - Langlands.RealCoveringGroups.IsParabolicallyPositive
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.smul
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.simple
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.nonneg
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.outside
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.zero_iff
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.factor
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Strict positivity outside the Levi

Let $`\Delta`$ be a base in a finite reduced crystallographic root
system, and let $`J\subseteq\Delta`$ determine a standard Levi.

**Definition.** A real linear functional $`\lambda`$ on the space of
cocharacters is strictly positive for this parabolic if
$`\lambda(\alpha^\vee)=0`$ for $`\alpha\in J`$ and
$`\lambda(\alpha^\vee)>0`$ for $`\alpha\in\Delta\setminus J`$.

**Proposition.** Every strictly positive real multiple of $`\lambda`$
is again strictly positive for the same parabolic. For such $`\lambda`$
the value
$`\lambda(\beta^\vee)`$ is nonnegative on each positive root $`\beta`$,
and vanishes precisely when
$`\beta^\vee\in\mathrm{span}_{\mathbb R}(J^\vee)`$.
If no inversion of $`w`$ belongs to the Levi, each parameter in
a reduced factorization of $`w`$ is strictly positive.

**Proof.** Multiplication by a positive real preserves both the
vanishing and the strict inequalities. Expand $`\beta^\vee`$ as a nonnegative integral combination
of simple coroots. Every summand has nonnegative value. If all
positive coefficients occur on $`J`$, the coroot is in the span of
the Levi coroots. Otherwise at least one summand has strictly positive
value. Conversely, the span of the Levi coroots is in the kernel of
$`\lambda`$. For a reduced word, the inverse of each suffix carries
the simple root of the preceding letter to a positive inversion of
the product, by [[node:unitary_shimura.standard_factorization|the
reduced word calculation]]. Apply the first assertion. $`\square`$
