---
id: affine_group_schemes.open_group_hom
title: Surjectivity of open group homomorphisms
kind: theorem
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.OpenGroupHom
  declarations:
  - Langlands.AlgebraicGeometry.surjective_of_isOpenMap_groupHom_of_isAlgClosed
  - Langlands.AlgebraicGeometry.surjective_of_universallyOpen_groupHom
verification:
  alignment: pending
---

# Surjectivity of open group homomorphisms

**Proposition.** Let $`f\colon G\to H`$ be a homomorphism of group schemes
locally of finite type over a field $`k`$.

1. If $`k`$ is algebraically closed, $`H`$ is connected, and $`f`$ is open, then
   $`f`$ is surjective.
2. If $`H`$ is geometrically connected and $`f`$ is universally open, then
   $`f`$ is surjective.

**Proof.** For (1), let $`U=f(G)`$. Every closed point $`y`$ of $`H`$ in $`U`$
has a closed point of $`G`$ above it, since its inverse image is nonempty
and closed in the Jacobson space $`G`$. Thus the closed points in $`U`$
form the image subgroup of $`G(k)\to H(k)`$. Let $`V`$ be the union of the
right translates $`Ub`$ for $`b\in H(k)`$ outside $`U`$. The intersection
$`U\cap V`$ is open and has no closed point, by the subgroup property.
Hence it is empty. Since the identity lies in $`U`$, every closed point
outside $`U`$ belongs to $`V`$. The complement of $`U\cup V`$ is closed and
has no closed point, so it is empty. Hence $`U`$ is both open and closed.
The connectedness of $`H`$ and the presence of the identity in $`U`$ imply
$`U=H`$.

For (2), extend scalars to an algebraic closure of $`k`$. The resulting
homomorphism satisfies the hypotheses of (1). Surjectivity descends
because the projection from the scalar extension of $`H`$ to $`H`$ is
surjective. $`\square`$
