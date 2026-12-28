---
id: unitary_shimura.sl2_tangent_matrix
title: The tangent Lie algebra of the real special linear group and its standard generators
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.sl2_lie_group
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.rank_one_rotation_lift
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3) and the integration paragraph, p. 710; source rotations following (4.7), p. 711
generality:
  reviewed: true
  prompt: Is the identification induced by the actual matrix inclusion, with preservation of the original tangent Lie bracket proved rather than assumed?
  verdict: The actual inclusion differential is a linear equivalence onto the existing trace-zero matrices. Its bracket preservation follows from the actual left-invariant vector fields and chart naturality. It identifies the actual rotation derivative with the existing compact generator, and the actual positive-diagonal derivative with the existing diagonal generator H. Integration of Lie homomorphisms and existence of the connected source cover are not asserted.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2TangentSpace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2DiagonalDifferential
  declarations:
  - Langlands.RealCoveringGroups.sl2InclusionDifferential
  - Langlands.RealCoveringGroups.sl2InclusionDifferential_apply
  - Langlands.RealCoveringGroups.trace_sl2InclusionDifferential
  - Langlands.RealCoveringGroups.sl2TangentLinearEquiv
  - Langlands.RealCoveringGroups.contMDiff_sl2Inclusion
  - Langlands.RealCoveringGroups.mfderiv_sl2Entry_one
  - Langlands.RealCoveringGroups.sl2TangentLinearEquiv_rotation_generator
  - Langlands.RealCoveringGroups.sl2TangentLinearEquiv_map_lie
  - Langlands.RealCoveringGroups.sl2TangentLieEquiv
  - Langlands.RealCoveringGroups.contMDiff_sl2Diagonal
  - Langlands.RealCoveringGroups.sl2TangentLinearEquiv_diagonal_generator
  - Langlands.RealCoveringGroups.contMDiff_sl2Unipotent
  - Langlands.RealCoveringGroups.sl2TangentLieEquiv_unipotent_generator
  - Langlands.RealCoveringGroups.hasDerivAt_comp_sl2Unipotent
---

# The tangent Lie algebra of the real special linear group and its standard generators

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), equation (4.3) and the integration paragraph, p. 710; source rotations following (4.7), p. 711. Those passages use the standard Lie algebra identification for the matrix special linear group. The following explicit differential and bracket calculations are auxiliary results; they are not a separately numbered theorem of ABPTV.

Let $`S=\mathrm{SL}_2(\mathbb R)`$, equipped with the topology and smooth structure of [[node:unitary_shimura.sl2_lie_group]]. Let $`\iota:S\to M_2(\mathbb R)`$ be the matrix inclusion. Write

$$
\mathfrak{sl}_2(\mathbb R)=\lbrace X\in M_2(\mathbb R):\mathrm{tr}(X)=0\rbrace.
$$

Use the global coordinates

$$
\chi\begin{pmatrix}a&b\\ c&d\end{pmatrix}
=\left(a,c,\frac{ab+cd}{a^2+c^2}\right).
$$

Thus $`\chi(1)=(1,0,0)`$, and a tangent vector at the identity is represented by $`(u,v,w)\in\mathbb R^3`$.

**Theorem.** The inclusion $`\iota`$ is smooth. Its differential at the identity is

$$
d\iota_1(u,v,w)=\begin{pmatrix}u&w-v\\ v&-u\end{pmatrix}.
$$

Its image is exactly $`\mathfrak{sl}_2(\mathbb R)`$, and it induces a real linear isomorphism

$$
T_1S\longrightarrow\mathfrak{sl}_2(\mathbb R).
$$

The inverse sends a trace-zero matrix $`X`$ to

$$
\bigl(X_{11},X_{21},X_{12}+X_{21}\bigr),
$$

where the matrix indices in this display are $`1,2`$.

Moreover, for all $`X,Y\in T_1S`$,

$$
d\iota_1([X,Y])=[d\iota_1(X),d\iota_1(Y)],
$$

where the bracket on $`T_1S`$ is defined by the left-invariant vector fields of the actual Lie group, and the bracket on the right is the matrix commutator. Thus the displayed linear isomorphism is a Lie algebra isomorphism.

Let $`R:\mathbb R\to S`$ be the [[node:unitary_shimura.rank_one_rotation_lift|matrix rotation]]

$$
R(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.
$$

Under this linear isomorphism, $`dR_0(1)`$ is the [[node:unitary_shimura.normalized_root_homomorphisms|standard compact generator]]

$$
J=E-F=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$

The original positive diagonal curve is

$$
A(t)=\begin{pmatrix}e^t&0\\0&e^{-t}\end{pmatrix},\qquad t\in\mathbb R.
$$

It is smooth for the same special-linear atlas. Its actual tangent satisfies

$$
d\iota_1\bigl(dA_0(1)\bigr)=H,
\qquad H=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

This is the source differential used in the diagonal comparison preceding ABPTV (4.7), p. 711.

The upper unipotent curve

$$
U(u)=\left(\begin{smallmatrix}1&u\\0&1\end{smallmatrix}\right)
$$


is also smooth in the original atlas. Its matrix derivative at zero is


$$
E=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right).
$$

Hence its tangent is
the inverse image of $`E`$ under $`d\iota_1`$. For any smooth map $`f`$ from
$`S`$ to a real normed vector space, the derivative of $`f\circ U`$ at
zero is $`df_1\bigl((d\iota_1)^{-1}E\bigr)`$ by the chain rule.

**Proof.** Smoothness of the four matrix coefficients proves smoothness of the inclusion. Its expression in the global chart is

$$
\iota\circ\chi^{-1}(a,c,x)=
\begin{pmatrix}
a&ax-c/(a^2+c^2)\\
c&cx+a/(a^2+c^2)
\end{pmatrix}.
$$

Differentiating at $`(1,0,0)`$ gives the asserted formula. The resulting matrix has trace zero. Conversely, if $`\mathrm{tr}(X)=0`$, then $`X_{22}=-X_{11}`$, so substitution of the stated inverse recovers all four entries of $`X`$. Substitution in the opposite order recovers $`(u,v,w)`$. This proves the linear isomorphism.

For the bracket comparison, write $`T=d\iota_1`$. For $`X=(r,s,t)`$, let $`V_X`$ be the actual left-invariant vector field determined by $`X`$. Differentiating left multiplication and the matrix inclusion gives

$$
d\iota_g(V_X(g))=gT(X).
$$

At $`p=(a,c,x)=\chi(g)`$, put $`D=a^2+c^2`$. Differentiating the three coordinate functions therefore gives

$$
V_X(p)=\left(
ar+(ax-c/D)s,\quad
cr+(cx+a/D)s,\quad
t-s-2xr+s(D^{-2}-x^2)
\right).
$$

Here the same symbol denotes the coordinate expression of the vector field. Since $`D>0`$ on the coordinate domain, this expression is smooth. At $`p_0=(1,0,0)`$ one has $`V_X(p_0)=X`$, and

$$
dV_{X,p_0}(h,k,l)
=\left(rh+s(l-k),\space rk-sh,\space-2rl-4sh\right).
$$

For $`Y=(r',s',t')`$, naturality of the vector-field bracket under $`\chi`$ gives

$$
[X,Y]=dV_{Y,p_0}(X)-dV_{X,p_0}(Y)
=\left(ts'-st',\space2(sr'-rs'),\quad
2(rt'-tr')+4(sr'-rs')\right).
$$

Substitution into the formula for $`T`$ and multiplication of the two matrices $`T(X)`$ and $`T(Y)`$ show that $`T([X,Y])=T(X)T(Y)-T(Y)T(X)`$. This proves preservation of the bracket.

Finally, differentiation of the four trigonometric entries gives $`(\iota\circ R)'(0)=J`$. The chain rule yields $`d\iota_1(dR_0(1))=J`$. $`\square`$

The theorem constructs the comparison on the original matrix group and its actual tangent Lie algebra. Existence of the connected rank-one covering group and integration of root Lie algebra homomorphisms remain separate assertions.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/00_prerequisites/03_special_linear_group/sl2_tangent_matrix.md) includes supplementary proofs for this entry.
