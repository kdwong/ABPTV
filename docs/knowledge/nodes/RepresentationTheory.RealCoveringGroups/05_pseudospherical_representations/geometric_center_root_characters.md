---
id: unitary_shimura.geometric_center_root_characters
title: Root character values at central complex points
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_isogeny_center
- unitary_shimura.root_endpoint_and_weyl_comparisons
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanCenterBound
  declarations:
  - Langlands.RealCoveringGroups.characterCoordinate_eq_one_of_complex_center
verification:
  alignment: pending
---

# Root character values at central complex points

**Proposition.** Let $`G`$ be a smooth affine real algebraic group, let $`T`$
be an affine real algebraic group with a morphism $`j\colon T\to G`$, and
let $`\chi\colon T\to\mathbb G_m`$ be an algebraic character. Suppose that
a nonzero real tangent vector $`v`$ has algebraic adjoint weight $`\chi`$,
meaning that for every real algebra $`B`$, conjugation by a point $`t\in T(B)`$ acts on the extension of $`v`$ to $`B`$ by the scalar $`\chi(t)`$.
If $`t\in T(\mathbb C)`$ and $`j(t)`$ is central in $`G(\mathbb C)`$, then
$`\chi(t)=1`$.

**Proof.** Extend $`j(t)`$ to the complex dual numbers
$`\mathbb C[\varepsilon]/(\varepsilon^2)`$. The resulting point is central
and therefore fixes the extension of the tangent point of $`v`$.
The weight equation states that conjugation multiplies the
$`\varepsilon`$-coefficient of evaluation at the tangent point by
$`\chi(t)`$. Since $`v\ne0`$, some regular function has a nonzero coefficient.
Cancelling it gives $`\chi(t)=1`$. $`\square`$
