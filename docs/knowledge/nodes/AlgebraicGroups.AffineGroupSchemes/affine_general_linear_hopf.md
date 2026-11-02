---
id: affine_group_schemes.affine_general_linear_hopf
title: The general linear Hopf algebra over an affine base
kind: proposition
status: proved
primary_topic: AlgebraicGroups.AffineGroupSchemes
topics:
- AlgebraicGroups.AffineGroupSchemes
uses:
- affine_group_schemes.general_linear_group_scheme
- affine_group_schemes.coordinate_hopf_algebra_of_group_scheme
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGeometry.GeneralLinearHopf
  declarations:
  - Langlands.AlgebraicGeometry.Examples.GLn.hopfAlgebra
  - Langlands.AlgebraicGeometry.Examples.GLn.grpObj
  - Langlands.AlgebraicGeometry.Examples.GLn.over_eq_reusedGeneralLinear
  - Langlands.AlgebraicGeometry.Examples.GLn.groupObject_eq_reusedGeneralLinear
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Standard algebraic background for the integration paragraph following (4.3), p. 710
---

# The general linear Hopf algebra over an affine base

Let $R$ be a commutative ring and let $n$ be a nonnegative integer.
Let $A=R[x_{ij}]_{\det(x_{ij})}$ be the original determinant-localization
coordinate ring of the general linear scheme over $\operatorname{Spec}R$.

**Proposition.** The standard matrix comultiplication, counit, and antipode
give $A$ its usual Hopf algebra structure. The original over-scheme
$\operatorname{Spec}A\to\operatorname{Spec}R$ is consequently a group
object. Its over-scheme and its entire group object agree with the same
general linear group obtained from that Hopf algebra by relative spectrum.
All assertions hold on the original coordinate ring and scheme.

**Proof.** The determinant localization is the same algebra used by the
checked general linear Hopf construction. Apply that Hopf structure to
the original ring and apply the existing relative-spectrum group-object
construction. The underlying over-scheme and the full group object
then agree by their definitions. $\square$

**Source in ABPTV.** This is standard algebraic background for the linearity
used in the integration paragraph following (4.3), p. 710, of
[ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3). It is not a numbered
assertion of ABPTV and does not claim the remaining smoothness or
arbitrary-base assertions of the older general-linear definition.
