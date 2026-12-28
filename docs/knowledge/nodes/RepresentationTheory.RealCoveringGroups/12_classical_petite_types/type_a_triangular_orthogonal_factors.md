---
id: unitary_shimura.type_a_triangular_orthogonal_factors
title: Smooth triangular and orthogonal factors in real type A
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.type_a_spherical_inducing_character
- unitary_shimura.linear_pseudospherical_criteria
---

# Smooth triangular and orthogonal factors in real type A

**Proposition.** Let $`B`$ be the upper triangular subgroup of
$`G=\mathrm{GL}(n,\mathbb R)`$ and let $`K=\mathrm{O}(n)`$.
There are smooth maps $`b,q\colon G\to G`$ such that for every $`g\in G`$,
$`b(g)`$ belongs to $`B`$, $`q(g)`$ belongs to $`K`$, and $`b(g)q(g)=g`$.

**Proof.** Apply Gram–Schmidt orthonormalization to the rows of $`g`$
in decreasing order. Let $`q(g)`$ be the matrix with these orthonormal
rows, in their original positions. For $`i>j`$, the $`j`$th row of $`q(g)`$
is orthogonal to the $`i`$th row of $`g`$. Thus the $`(i,j)`$ entry of
$`b(g)=gq(g)^{\mathsf T}`$ is zero. Both factors are invertible and
$`q(g)^{\mathsf T}q(g)=I`$, so $`b(g)q(g)=g`$. Since the rows of $`g`$
are independent, every residual vector in Gram–Schmidt is nonzero.
Induction in the Gram–Schmidt formula shows that the residual vectors
and their normalizations are smooth functions of $`g`$. Consequently the
two factors are smooth. $`\square`$

**Proposition.** In the smooth compact-finite normalized spherical
principal series of $`G`$, evaluation at the identity identifies the
$`\mathrm{SO}(n)`$-fixed space with $`\mathbb C`$. Its vector taking
the value $`1`$ at the identity is also fixed by $`\mathrm{O}(n)`$.

**Proof.** An upper triangular orthogonal matrix is diagonal, since
its inverse is upper triangular and equals its transpose. Its
diagonal entries are $`1`$ or $`-1`$. The normalized spherical character
is therefore trivial on the intersection $`B\cap K`$. Extend the
constant function $`1`$ on $`K`$ by inducing equivariance. The extension
is smooth because it evaluates the inducing character on the smooth
triangular factor from the preceding proposition. It is $`K`$-fixed
and takes the value $`1`$ at the identity.

For $`q\in K`$, determinant normalization writes $`q=d\thinspace s`$ with $`d`$
diagonal and $`s\in\mathrm{SO}(n)`$. The preceding factorization
thus gives $`G=B\mathrm{SO}(n)`$. An $`\mathrm{SO}(n)`$-fixed
inducing function is consequently determined by its value at the
identity. This proves the asserted identification. $`\square`$

**Corollary.** The $`\mathrm{O}(n)`$-fixed subspace of the general
linear spherical principal series has dimension one.

**Proof.** It is a subspace of the $`\mathrm{SO}(n)`$-fixed line
and contains the normalized generator. $`\square`$

**Corollary.** The general linear spherical principal series has a
distinguished simple subquotient containing the trivial orthogonal type.
The trivial orthogonal type has multiplicity one in this subquotient.

**Proof.** In the atlas obtained from the two open determinant cosets,
the inclusion of the orthogonal subgroup is smooth. The compact action
on the smooth compact-finite inducing space is therefore smooth and
locally finite. The one-dimensional orthogonal fixed line gives the
distinguished subquotient for the trivial orthogonal type. $`\square`$

The earlier Lean edition contains supporting arguments in [`TypeASphericalDistinguishedQuotient.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeASphericalDistinguishedQuotient.lean#L44) and [`TypeASphericalFixedLine.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeASphericalFixedLine.lean).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeATriangularOrthogonalFactors.lean#L153) contains the formal proof of this independent result.
