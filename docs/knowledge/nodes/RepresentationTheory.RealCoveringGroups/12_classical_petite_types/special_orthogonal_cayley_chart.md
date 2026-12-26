---
id: unitary_shimura.special_orthogonal_cayley_chart
title: Cayley coordinates on the real special orthogonal group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.special_orthogonal_connected
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialOrthogonalCayleyChart
  declarations:
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyDomain
  - Langlands.RealCoveringGroups.one_mem_specialOrthogonalCayleyDomain
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyChart
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyChart_source
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyChart_apply
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyChart_symm_apply
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyChartedSpace
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyIsManifold
  - Langlands.RealCoveringGroups.contMDiff_specialOrthogonalCayley_coe
  - Langlands.RealCoveringGroups.contMDiff_specialOrthogonalCayley_entry
  - Langlands.RealCoveringGroups.contMDiff_into_specialOrthogonalCayley
  - Langlands.RealCoveringGroups.contMDiff_into_specialOrthogonalCayley_of_entries
  - Langlands.RealCoveringGroups.specialOrthogonalCayleyLieGroup
  - Langlands.RealCoveringGroups.compactSpace_standardSpecialOrthogonal
  - Langlands.RealCoveringGroups.hasFDerivAt_specialOrthogonalInverseCayley_zero
  - Langlands.RealCoveringGroups.mfderiv_specialOrthogonalCayley_coe_one
  - Langlands.RealCoveringGroups.hasDerivAt_specialOrthogonalCayley_curve
  - Langlands.RealCoveringGroups.exists_specialOrthogonalCayleyLieEquiv_so
verification:
  alignment: pending
---

# Cayley coordinates on the real special orthogonal group

Let $`J`$ be a finite set, let $`K=\mathrm{SO}(J,\mathbb R)`$ have the
subspace topology of the real matrix space, and write $`\mathfrak s`$
for its space of skew-symmetric matrices with the analogous topology.
Put $`U=\lbrace g\in K:\det(g+1)\ne0\rbrace`$.

**Proposition.** The set $`U`$ is an open neighbourhood of $`1`$ in $`K`$.
The map $`g\mapsto(g-1)(g+1)^{-1}`$ is a homeomorphism from $`U`$ onto
$`\mathfrak s`$, with inverse $`X\mapsto(1+X)(1-X)^{-1}`$.

**Proof.** For a real skew-symmetric matrix $`X`$ and a real vector $`v`$,
one has $`v^{\mathsf T}Xv=0`$. If $`(1-X)v=0`$, this identity implies
$`v^{\mathsf T}v=0`$, hence $`v=0`$. Thus $`1-X`$ is invertible.

Given $`g\in U`$, put $`S=(g-1)(g+1)^{-1}`$. The relation
$`S(g+1)=g-1`$ gives

$$
(g+1)^{\mathsf T}(S+S^{\mathsf T})(g+1)
=(g+1)^{\mathsf T}(g-1)+(g-1)^{\mathsf T}(g+1)=0.
$$

Cancellation proves that $`S`$ is skew-symmetric.

Given $`X\in\mathfrak s`$, put $`g=(1+X)(1-X)^{-1}`$. Since
$`(1+X)^{\mathsf T}(1+X)=(1-X)^{\mathsf T}(1-X)`$, one has
$`g^{\mathsf T}g=1`$. Since $`(1+X)^{\mathsf T}=1-X`$, the two determinants
are equal, so $`\det g=1`$. Moreover $`(g+1)(1-X)=2I`$, which implies
$`g\in U`$. Each numerator commutes with its denominator. Thus
$`(g+1)S=g-1`$ and $`(1-X)g=1+X`$, and rearranging these identities gives
the two inverse formulas. Continuity follows from the adjugate formula for
inversion on the set where the determinant is nonzero. The same
determinant criterion gives openness, and $`\det(2I)=2^{|J|}\ne0`$ places
$`1`$ in $`U`$. $`\square`$

**Proposition.** The left translates of the Cayley chart define a
smooth manifold structure on $`K`$ in its inherited topology.

**Proof.** For $`g\in K`$ take the chart $`a\mapsto\chi(g^{-1}a)`$ on
$`gU`$, where $`\chi`$ is the Cayley coordinate. The inverse chart is
$`X\mapsto g\chi^{-1}(X)`$. The transition from the chart about $`g`$
to the chart about $`h`$ is $`X\mapsto\chi(h^{-1}g\chi^{-1}(X))`$ on
its domain. Multiplication is bilinear and inversion is smooth
on invertible matrices. The transition therefore is smooth as a
map into the matrix space. Its values lie in $`\mathfrak s`$, so
composing with the linear projection $`A\mapsto(A-A^{\mathsf T})/2`$
proves smoothness as a map into $`\mathfrak s`$. $`\square`$

**Proposition.** The translated Cayley atlas makes $`K`$ a Lie group.
If $`N`$ is a real smooth manifold, a map $`f\colon N\to K`$ is smooth
if and only if its matrix-valued composite with the inclusion of
$`K`$ into the real matrix space is smooth.

**Proof.** In the translated charts the inclusion is given by
$`X\mapsto g\chi^{-1}(X)`$, which is smooth. Conversely, smoothness of
the composite implies continuity of $`f`$ in the subspace topology.
For each $`x\in N`$, put $`g=f(x)`$. Near $`x`$ the expression
$`\chi(g^{-1}f)`$ is the composite of smooth matrix-valued operations,
since $`g^{-1}f+1`$ is invertible there. The skew projection shows that
the chart expression is smooth with values in $`\mathfrak s`$.
Multiplication is therefore smooth because matrix multiplication
is smooth. Inversion is smooth because its matrix expression on $`K`$
is transpose. $`\square`$

Smoothness of a matrix-valued map is equivalent to smoothness of
its coefficients, since each coordinate projection is linear and
the matrix is the sum of its coefficients times the matrix units.

**Proposition.** The group $`K`$ is compact in its inherited topology.

**Proof.** The equations $`gg^{\mathsf T}=1`$ and $`\det g=1`$ define a
closed subset of the matrix space. Each row of a matrix satisfying
the first equation has Euclidean norm one. Thus every entry lies
in $`[-1,1]`$, and the indicated closed subset is contained in a
finite product of compact intervals. $`\square`$

**Proposition.** In the Cayley coordinates, the differential at the
identity of the matrix inclusion of $`K`$ is $`X\mapsto 2X`$.

**Proof.** The chart at the identity sends the identity to $`0`$.
In that chart the inclusion is $`X\mapsto(1+X)(1-X)^{-1}`$.
Matrix inversion has differential $`Y\mapsto -Y`$ at the identity,
so the differentials of both factors at $`0`$ are the inclusion of the
skew-symmetric matrices. Both factors take the value $`1`$ at $`0`$.
The product rule gives the stated differential. $`\square`$

For a smooth curve $`\gamma\colon\mathbb R\to K`$ with $`\gamma(0)=1`$,
the chain rule gives the matrix velocity $`2X`$, where $`X`$ is the
velocity of $`\gamma`$ at $`0`$ in Cayley coordinates.

**Corollary.** The differential of the inclusion of $`K`$ into the
invertible matrices identifies the tangent Lie algebra of $`K`$ with
$`\mathfrak s`$ endowed with the commutator bracket. In the specified
Cayley coordinates the identification is $`X\mapsto 2X`$.

**Proof.** The inclusion is a smooth group homomorphism. Its
differential preserves Lie brackets, and the tangent Lie algebra
of the invertible matrices is the full matrix space with the
commutator bracket. The preceding proposition identifies the
differential with multiplication by $`2`$ followed by inclusion.
Since $`2`$ is nonzero, the differential is an isomorphism onto
$`\mathfrak s`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SpecialOrthogonalCayleyChart.lean#L264) includes supplementary proofs for this entry.
