---
id: unitary_shimura.special_linear_cofactor_chart
title: Cofactor coordinates on the real special linear group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearCofactorChart
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorCartanInvolution
  declarations:
  - Langlands.RealCoveringGroups.specialLinearCofactorSpace
  - Langlands.RealCoveringGroups.specialLinearCofactorChart
  - Langlands.RealCoveringGroups.specialLinearCofactorChart_source
  - Langlands.RealCoveringGroups.specialLinearCofactorChart_target
  - Langlands.RealCoveringGroups.specialLinearCofactorChart_apply
  - Langlands.RealCoveringGroups.specialLinearCofactorChart_symm_apply
  - Langlands.RealCoveringGroups.specialLinearCofactorChartedSpace
  - Langlands.RealCoveringGroups.specialLinearCofactorIsManifold
  - Langlands.RealCoveringGroups.contMDiff_specialLinearCofactor_val
  - Langlands.RealCoveringGroups.contMDiff_specialLinearCofactor_entry
  - Langlands.RealCoveringGroups.contMDiff_into_specialLinearCofactor
  - Langlands.RealCoveringGroups.contMDiff_into_specialLinearCofactor_of_entries
  - Langlands.RealCoveringGroups.specialLinearCofactorLieGroup
  - Langlands.RealCoveringGroups.mfderiv_specialLinearCofactor_val_one_apply
  - Langlands.RealCoveringGroups.exists_specialLinearCofactorLieEquiv_sl
  - Langlands.RealCoveringGroups.typeAInverseTranspose
  - Langlands.RealCoveringGroups.typeAInverseTranspose_fixed_iff
  - Langlands.RealCoveringGroups.contMDiff_typeAInverseTranspose
  - Langlands.RealCoveringGroups.typeACofactorInverseTranspose_mfderiv_matrix
verification:
  alignment: pending
---

# Cofactor coordinates on the real special linear group

Let $`J`$ be a finite set with a distinguished element $`j`$. Let
$`M=\mathrm{Mat}_{J}(\mathbb R)`$, let $`G=\mathrm{SL}(J,\mathbb R)`$
with the inherited matrix topology, and let $`S_j=\lbrace B\in M:B_{jj}=0\rbrace`$.
Write $`c_j(A)`$ for the determinant obtained by replacing row $`j`$ of $`A`$
by the $`j`$th standard row.

**Proposition.** On the open neighbourhood $`\lbrace A\in G:c_j(A)\ne0\rbrace`$ of the
identity, the map

$$
A\longmapsto A-A_{jj}E_{jj}
$$

is a chart onto $`\lbrace B\in S_j:c_j(B)\ne0\rbrace`$. Its inverse is the map

$$
B\longmapsto B+\frac{1-\det B}{c_j(B)}E_{jj}.
$$

The left translates of this chart make $`G`$ a Lie group. A map from a
smooth real manifold into $`G`$ is smooth if and only if each of its
matrix coefficients is smooth.

**Proof.** For any $`A\in M`$ and $`t\in\mathbb R`$, multilinearity in row $`j`$
gives

$$
\det(A+tE_{jj})=\det A+t c_j(A),
\qquad c_j(A+tE_{jj})=c_j(A).
$$

The second identity follows because the row used to compute the
cofactor is the same on both sides. These identities prove that the
displayed chart and inverse are mutually inverse on the stated open
sets. The equality $`c_j(1)=1`$ shows that the left translates of the
source cover $`G`$.

A transition map is a composition of the inverse coordinate formula,
left multiplication by a fixed matrix, and the linear projection
$`A\mapsto A-A_{jj}E_{jj}`$. The inverse formula is smooth on its domain,
so the transitions are smooth. In particular the matrix inclusion is
smooth, by its expression in the inverse coordinates. If the matrix
coefficients of a map to $`G`$ are smooth, then its coordinate expression
near each point is a fixed left multiplication followed by the linear
projection above. Hence the map to $`G`$ is smooth. Multiplication has
polynomial matrix coefficients and inversion on $`G`$ is given by the
adjugate, so the coefficient criterion proves smoothness of both
group operations. $`\square`$

**Proposition.** The differential of the matrix inclusion at the
identity is

$$
X\longmapsto X-\mathrm{tr}(X)E_{jj},\qquad X\in S_j.
$$

It is an isomorphism of the tangent Lie algebra of $`G`$ onto the
trace-zero matrices with their commutator bracket.

**Proof.** The differential of the determinant at the identity is
the trace, as follows by taking the linear coefficient of
$`\det(1+tX)`$. The differential of the inverse chart has image in
the trace-zero space because its determinant is identically one.
Moreover, the linear projection to $`S_j`$ composed with this
differential is the identity of $`S_j`$. Hence the differential takes
$`X`$ to the unique trace-zero matrix obtained by adding a multiple
of $`E_{jj}`$ to $`X`$. Its inverse is the projection to $`S_j`$.
The matrix inclusion factors through the smooth group homomorphism
to the units of the matrix algebra. Its differential therefore
preserves brackets. $`\square`$

**Proposition.** The map $`\theta(g)=(g^{-1})^{\mathsf T}`$ is a smooth
involutive automorphism of $`G`$ with fixed subgroup
$`\mathrm{SO}(J,\mathbb R)`$. Under the trace-zero matrix
identification, its differential acts by $`X\mapsto-X^{\mathsf T}`$.

**Proof.** Inversion and transpose both reverse multiplication, and
they commute. Thus their composition is an involutive automorphism.
The fixed-point equation is equivalent to $`g^{\mathsf T}g=1`$.
The matrix coefficients of $`\theta`$ are those of inversion with
their indices interchanged, which proves smoothness in the cofactor
atlas. The derivative of inversion at the identity is minus the
identity, and transpose is a linear map of the matrix space. The
chain rule gives the stated differential. $`\square`$
