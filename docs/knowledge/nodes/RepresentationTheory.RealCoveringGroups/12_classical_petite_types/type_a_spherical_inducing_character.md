---
id: unitary_shimura.type_a_spherical_inducing_character
title: The spherical inducing character for real type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_principal_series
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.differentiated_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInducingCharacter
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInductionRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalCentralDirections
  declarations:
  - Langlands.RealCoveringGroups.typeAUpperTriangularSubgroup
  - Langlands.RealCoveringGroups.typeAUpperTriangularLog
  - Langlands.RealCoveringGroups.typeAUpperTriangularLog_sum
  - Langlands.RealCoveringGroups.typeAUpperTriangularLog_eq_const_of_diag_abs
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_typeA_eq_one_of_diag_abs
  - Langlands.RealCoveringGroups.typeASplitCartanSum
  - Langlands.RealCoveringGroups.typeASplitCartanProjection
  - Langlands.RealCoveringGroups.typeAUpperTriangularLog_mem_splitCartanSum_ker
  - Langlands.RealCoveringGroups.existsUnique_typeACentralTrivialParameter
  - Langlands.RealCoveringGroups.exists_equiv_typeASphericalInductionRestriction
  - Langlands.RealCoveringGroups.exists_equiv_typeASphericalPrincipalSeriesRestriction
  - Langlands.RealCoveringGroups.exists_typeASpecialLinear_tangent_decomposition
  - Langlands.RealCoveringGroups.exists_typeASpecialLinear_tangent_projection
  - Langlands.RealCoveringGroups.typeASphericalInducingFunction_scalar
  - Langlands.RealCoveringGroups.rightTranslationDerivative_typeASpherical_scalar
  - Langlands.RealCoveringGroups.typeASphericalDifferentiatedAction_ofProjection
  - Langlands.RealCoveringGroups.range_typeASphericalDifferentiatedAction_comp
verification:
  alignment: pending
---

# The spherical inducing character for real type A

**Definition.** Let $B\subset\operatorname{GL}(n,\mathbb R)$ be the
subgroup of invertible upper triangular matrices. Its split Cartan
logarithm is the map $L\colon B\to\mathbb R^n$ with coordinates
$L(b)_i=\log |b_{ii}|$.

**Proposition.** The map $L$ is a homomorphism from $B$ to the additive
group of $\mathbb R^n$, and $\sum_i L(b)_i=\log|\det b|$ for all
$b\in B$. If the diagonal entries of $b$ have the same positive
absolute value $c$, then $L(b)=(\log c)\mathbf 1$, where
$\mathbf 1=(1,\ldots,1)$.

**Proof.** The $i$th diagonal entry of a product of two upper triangular
matrices is the product of their $i$th diagonal entries. All diagonal
entries are nonzero, since their product is the determinant. The
logarithm of the absolute value of a product is the sum of the
logarithms of the absolute values. This proves the homomorphism
assertion and the determinant formula. The last assertion follows
from the coordinate formula for $L$. $\square$

**Proposition.** For $n>0$, let $\mathfrak a_S$ be the hyperplane
$\sum_i a_i=0$ in $\mathbb R^n$. Then $L(b)\in\mathfrak a_S$ for
$b\in B\cap\operatorname{SL}(n,\mathbb R)$. Every complex-valued real
linear functional on $\mathfrak a_S$ extends uniquely to a functional
on $\mathbb R^n$ vanishing on $\mathbf 1$.

**Proof.** The determinant formula gives the first assertion. The
projection onto $\mathfrak a_S$ along $\mathbb R\mathbf 1$ is
$a\mapsto a-n^{-1}(\sum_i a_i)\mathbf 1$. Composition with this
projection gives the extension. The direct sum decomposition gives
uniqueness. $\square$

**Corollary.** Let $\nu$ be a complex linear parameter on the
complexified split Cartan, with $\nu(\mathbf 1)=0$. Suppose every
positive root in the normalization vanishes on $\mathbf 1$, as
does each root $a\mapsto a_i-a_j$ in type $A$. For the trivial
compact inducing character, the normalized inducing action of any
$b$ whose diagonal entries have the same absolute value is the identity.

**Proof.** The argument of the exponential defining the inducing scalar
is $(\nu+\rho)((\log c)\mathbf 1)=0$, where $\rho$ is half the sum of
the positive roots. The exponential is therefore $1$. $\square$

**Proposition.** Under the hypotheses of the corollary, put
$G=\operatorname{GL}(n,\mathbb R)$ and $S=\operatorname{SL}(n,\mathbb R)$.
Write $\chi$ for the normalized character of $B$, and use
$\chi|_{B\cap S}$ on $B\cap S$. Restriction to $S$ is an $S$-equivariant
linear isomorphism of the two spaces of inducing functions, with
right translation as the group action. The isomorphism identifies the
subspaces of smooth functions and has inverse $f\mapsto f\circ u_j$,
where $u_j$ is the [[node:unitary_shimura.type_a_positive_determinant|determinant normalization]].

**Proof.** For each $g\in G$ write $g=d(g)u_j(g)$ with $d(g)$ diagonal
and all diagonal entries of equal absolute value. Then $\chi(d(g))=1$,
so the values on $S$ determine an inducing function on $G$. For $b\in B$,
the element $a=u_j(bg)u_j(g)^{-1}$ equals $d(bg)^{-1}b\,d(g)$ in $G$.
Consequently $a\in B\cap S$ and $\chi(a)=\chi(b)$. The equivariance of
$f$ on $S$ gives $f(u_j(bg))=\chi(b)f(u_j(g))$. Thus the stated inverse
is defined on the inducing functions. Restriction commutes with
right translation by $S$. Smoothness in both directions follows from
the smooth inclusion of $S$ and the smoothness of $u_j$. $\square$

**Corollary.** Restriction identifies the smooth $\operatorname O(n)$-finite
inducing functions on $G$ with the smooth $\operatorname{SO}(n)$-finite
inducing functions on $S$. It intertwines the restricted compact action
and the complexified differential of right translation.

**Proof.** Since $\operatorname{SO}(n)$ has finite index in
$\operatorname O(n)$, finiteness for the two compact actions is equivalent.
On the inducing spaces the preceding isomorphism intertwines the
$\operatorname{SO}(n)$-actions, so it restricts to the stated subspaces.
The chain rule for the smooth inclusion $S\hookrightarrow G$ identifies
the real differentials of right translation. Complex linearity gives
the assertion for the complexified Lie algebra. $\square$

**Proposition.** Under the matrix differential, every tangent to $G$
is the sum of the image of a tangent under the differential of
$S\hookrightarrow G$ and a scalar matrix. The scalar matrices act by
zero on the spherical inducing functions of the preceding proposition.

**Proof.** Subtracting $n^{-1}\operatorname{tr}(X)$ times the identity
from any matrix $X$ gives a trace-zero matrix. These are exactly the
matrix differentials of tangents to $S$. For any invertible scalar
matrix $c$, the inducing character satisfies $\chi(c)=1$, and centrality
gives $f(gc)=f(cg)=f(g)$. Differentiating the curve of scalar matrices
$e^t I$ therefore gives zero in the identity-matrix direction. The
differential is real linear, so it vanishes on every scalar direction.
$\square$

**Proposition.** The differential of $S\hookrightarrow G$ has a Lie
algebra retraction. In the matrix realizations it sends $X$ to
$X-n^{-1}\operatorname{tr}(X)I$.

**Proof.** The displayed linear map takes values in trace-zero matrices
and fixes each trace-zero matrix. The discarded scalar summands
commute with every matrix, and a commutator has trace zero, so the map
preserves the Lie bracket. $\square$

**Corollary.** On the smooth compact-finite inducing functions, the
images in the endomorphism algebra of the two complexified Lie
algebras, via the inclusion of $S$ into $G$, coincide. The general
linear action is recovered from the special linear action by
complexifying the trace-zero projection.

**Proof.** By the proposition, the differential of the action on
every real general linear tangent is the differential of the action on
a special linear tangent. The assertion extends to finite sums of
simple tensors by complex linearity. The opposite inclusion follows
from the definition of restriction. $\square$
