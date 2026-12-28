---
id: harish_chandra.regular_at_point
title: The algebra of functions regular at a specified point
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_values
- harish_chandra.rational_linear_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularAtPoint
  declarations:
  - Langlands.HarishChandra.HasRegularValue.cancel
  - Langlands.HarishChandra.regularAtPoint
  - Langlands.HarishChandra.regular_solution
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebra of functions regular at a specified point

Fix a subset $`S`$ of a parameter space and a subalgebra $`R`$ of
complex-valued functions. Functions with regular value at $`y`$
equal to their actual value there form an algebra. If $`fg=h`$ on $`S`$ and at $`y`$, with $`f,h`$ in
this algebra and $`f(y)\ne0`$, then $`g`$ belongs to it as well.
For a linear system with finitely many unknowns and coefficients
in this algebra, assume the homogeneous system has trivial
kernel at $`y\in S`$. If a family of solutions exists on $`S`$, its
pairing with any row of this algebra is regular at $`y`$.

**Proof.** Write a quotient of two regular fractions by cross
multiplication. For the system perform elimination over the
algebra of functions regular at $`y`$. The resulting denominator
is nonzero at $`y`$, so the first assertion applies. $`\square`$
