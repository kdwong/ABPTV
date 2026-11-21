---
id: classical_and_exceptional_groups.symplectic_scheme_smooth
title: Smoothness of the symplectic group scheme over a field
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.bilinear_stabilizer_scheme
- classical_and_exceptional_groups.symplectic_affine_chart
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeSmooth
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.symplecticGroupScheme_smooth
verification:
  alignment: pending
---

# Smoothness of the symplectic group scheme over a field

**Proposition.** For every field $k$ and integer $r\geq 0$, the standard
symplectic group scheme $\operatorname{Sp}_{2r,k}$ is smooth over $k$.

**Proof.** The coordinate ring is a quotient of the general linear
coordinate ring, so the structure morphism is locally of finite type.
The [[node:classical_and_exceptional_groups.symplectic_affine_chart|affine chart at the identity]]
is nonempty and smooth over $k$. Let $\overline k$ be an algebraic
closure of $k$. The inverse image of the chart in
$\operatorname{Sp}_{2r,k}\times_k\overline k$ is nonempty and smooth.
Since the base change is locally of finite type over $\overline k$,
every nonempty locally closed subset contains a closed point. Choose
a closed point in the smooth open subset. Every closed point is
$\overline k$-rational, and translation carries the chosen point to any
other closed point. The smooth locus is invariant under these
translations, so its closed complement is empty. Faithfully flat
descent along $\operatorname{Spec}\overline k\to\operatorname{Spec}k$
gives the assertion. $\square$
