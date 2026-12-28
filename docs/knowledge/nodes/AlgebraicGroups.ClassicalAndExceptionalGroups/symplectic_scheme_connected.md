---
id: classical_and_exceptional_groups.symplectic_scheme_connected
title: Geometric connectedness of the symplectic group
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.symplectic_affine_chart
- classical_and_exceptional_groups.symplectic_chart_generation
- classical_and_exceptional_groups.symplectic_scheme_base_change
- classical_and_exceptional_groups.symplectic_scheme_points
- classical_and_exceptional_groups.symplectic_scheme_smooth
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeConnected
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticGroupScheme_geometricallyConnected
verification:
  alignment: pending
---

# Geometric connectedness of the symplectic group

**Proposition.** For every field $`k`$ and integer $`r\geq0`$, the
standard symplectic group scheme $`\mathrm{Sp}_{2r,k}`$ is
geometrically connected over $`k`$.

**Proof.** Suppose first that $`k`$ is algebraically closed, and put
$`G=\mathrm{Sp}_{2r,k}`$. The
[[node:classical_and_exceptional_groups.symplectic_affine_chart|block open]]
$`U`$ is irreducible because its coordinate ring is a polynomial algebra
over the determinant localization of the general linear coordinate
polynomial ring. It contains the identity, so it lies in the connected
component $`G^0`$ of the identity. If $`v`$ is a $`k`$-valued point of $`U`$,
right translation by $`v`$ carries $`U`$ to a connected subset containing
the image of $`v`$. Thus the translate lies in $`G^0`$.

Every closed point is the image of a $`k`$-valued point. By the
[[node:classical_and_exceptional_groups.symplectic_scheme_points|matrix point comparison]]
and the
[[node:classical_and_exceptional_groups.symplectic_chart_generation|two-factor decomposition]],
such a point is a product $`uv`$ with both $`u`$ and $`v`$ in $`U(k)`$.
Its image lies in the translate of $`U`$ by $`v`$ and therefore in $`G^0`$.
The closed points are dense because $`G`$ is locally of finite type
over $`k`$. Since the connected component is closed, $`G^0=G`$.

For an arbitrary field $`k`$, extend to an algebraic closure.
The base change is connected by the preceding argument and the
[[node:classical_and_exceptional_groups.symplectic_scheme_base_change|scalar extension isomorphism]].
The projection onto $`G`$ is surjective, so $`G`$ is connected.
Every field-valued base change of $`G`$ is the standard symplectic
scheme over the new field, to which this argument applies. $`\square`$
