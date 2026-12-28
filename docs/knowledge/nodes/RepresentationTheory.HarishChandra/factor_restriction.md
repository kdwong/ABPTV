---
id: harish_chandra.factor_restriction
title: Vanishing on a line in the divisor of a common factor
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.coefficient_factor
- harish_chandra.generic_along
- harish_chandra.regular_vectors
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.FactorRestriction
  declarations:
  - Langlands.HarishChandra.IsCoefficientFactor.vanishes_along
  - Langlands.HarishChandra.countable_support_of_coefficients
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Vanishing on a line in the divisor of a common factor

**Proposition.** Suppose $`A`$ has regular value at $`x`$ on $`U`$ and $`p`$ is a common local factor on a dense subset of $`U`$. On a line through $`x`$ contained in $`p=0`$ and meeting the complement of $`U`$ in at most countably many parameter values, each coefficient is zero off a countable set. If the compact space is admissible and countably spanned, then the entire operator is zero off a countable set.

**Proof.** For a coefficient $`c`$ write $`dc=b`$ on $`U`$ and $`ac=pg`$ on the dense set, where $`a(x)d(x)\ne0`$. Then $`ab=pgd`$ identically by density. On the indicated line $`ad`$ has only finitely many roots. At all other points of $`U`$ one has $`c=0`$. To conclude, use a countable spanning set of the source and, for each vector in this set, finitely many coordinates on the finite-dimensional space containing all its images. $`\square`$
