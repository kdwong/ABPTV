---
id: harish_chandra.hyperplane_divisor
title: Division by an affine linear form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_along
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.HyperplaneDivisor
  declarations:
  - Langlands.HarishChandra.hyperplane_divisor
  - Langlands.HarishChandra.hyperplane_nonzero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Division by an affine linear form

**Lemma.** Let $`L`$ be linear on a complex vector space, $`L(w)=1`$, and $`x`$ a point. Every polynomial function that vanishes on $`H=\lbrace y:L(y)=L(x)\rbrace`$ is divisible by $`L-L(x)`$. If $`p g`$ vanishes on $`H`$ and $`p`$ is nonzero at some point of $`H`$, then $`g`$ vanishes on $`H`$.

**Proof.** Subtract the pullback under $`z\mapsto z-(L(z)-L(x))w`$. The difference is divisible by $`L-L(x)`$ for every linear form, and this property is stable under addition and multiplication. For the second assertion, restrict to the line joining a point of $`H`$ where $`p`$ is nonzero to any other point of $`H`$. A product of two polynomials in one variable vanishes identically only if one factor does. $`\square`$
