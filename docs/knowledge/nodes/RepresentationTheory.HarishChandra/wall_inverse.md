---
id: harish_chandra.wall_inverse
title: The generic inverse across one wall
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_denominator
- harish_chandra.has_multiple
- harish_chandra.rational_transition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallInverse
  declarations:
  - Langlands.HarishChandra.wall_inverse
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The generic inverse across one wall

**Proposition.** Let $`A(t)`$ be a generically bijective family of compact intertwiners between rational admissible representations, regular at $`L(x)`$, with $`L(w)=1`$. Suppose $`p`$ is nonzero somewhere on $`L=L(x)`$. On the inverse image of the co-countable set of invertibility and regular definition, the inverse operators have coefficients in $`M(1)`$ relative to $`p`$.

**Proof.** By rational transition with the identity family, each coefficient of the inverse equals a rational function in $`t`$ after clearing a nonzero polynomial denominator. Its pullback preserves divisibility by $`p`$ by the cancellation lemma. $`\square`$
