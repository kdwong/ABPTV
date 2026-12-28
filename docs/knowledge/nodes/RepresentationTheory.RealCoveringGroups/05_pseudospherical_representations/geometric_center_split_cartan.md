---
id: unitary_shimura.geometric_center_split_cartan
title: The center on test schemes and the split torus
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.ReductiveGroups
uses:
- unitary_shimura.cocharacter_conjugation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanCenterBound
  declarations:
  - Langlands.RealCoveringGroups.center_le_splitTorus_points_on_testScheme
verification:
  alignment: pending
---

# The center on test schemes and the split torus

**Proposition.** Let $`G`$ be a smooth geometrically connected affine
algebraic group over $`\mathbb R`$. Let $`T`$ be a closed split torus in $`G`$
whose tangent image is a splitting Cartan subalgebra $`\mathfrak a`$ of
the real Lie algebra. Suppose $`\mathfrak a`$ contains an element $`H`$ on
which every root is nonzero. Then

$$
Z(G(U))\subseteq T(U)
$$

for every real test scheme $`U`$, where $`T(U)`$ is identified with its
image in $`G(U)`$.

**Proof.** Put $`s=\exp H`$. The algebraic centralizer of $`s`$ is $`T`$ by
the regular split Cartan centralizer theorem. Each $`x\in Z(G(U))`$
commutes with the point obtained by pulling $`s`$ back to $`U`$. Thus
$`x`$ satisfies the equalizer condition defining the algebraic
centralizer on $`U`$, and factors through $`T`$. $`\square`$
