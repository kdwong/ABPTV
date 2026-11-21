---
id: unitary_shimura.type_a_parabolic_coordinate_interchanges
title: Interblock coordinate interchanges in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_original_level_two_intertwiner
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicCoordinateInterchanges
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicIntertwinerComposition
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicImageMultiplicity
  declarations:
  - Langlands.RealCoveringGroups.typeAParabolicAdjacentInterchange_inducingCoordinates
  - Langlands.RealCoveringGroups.typeAParabolicAdjacentInterchange_separate
  - Langlands.RealCoveringGroups.typeAParabolicAdjacentInterchange_reverse_chain
  - Langlands.RealCoveringGroups.typeAParabolicIntertwiner_of_adjacent
  - Langlands.RealCoveringGroups.typeACompactMultiplicity_range_composition
verification:
  alignment: pending
---

# Interblock coordinate interchanges in type A

Let $J$ be a set of coordinate labels. Let $b\colon J\to\{0,1\}$
specify two blocks, and let $\lambda\colon J\to\mathbb R$ give the
coordinates. An admissible interchange swaps adjacent labels $x,y$
with $b(x)=1$ and $b(y)=0$ when $\lambda(x)-\lambda(y)\geq0$ and
$\lambda(x)-\lambda(y)\ne1$.

**Proposition.** Suppose $(x_1,\ldots,x_n)$ is weakly decreasing in
its $\lambda$-coordinates and, for all labels $x,y$ occurring in
different blocks, $\lambda(x)-\lambda(y)\ne1$. A finite sequence of
admissible interchanges puts the labels of block $0$ first and the
labels of block $1$ second, preserving the order within each block.

**Proof.** Proceed by induction on $n$. Apply the inductive hypothesis
to the sequence after the first label $x$. If $b(x)=0$, the resulting
sequence has the required form. If $b(x)=1$, interchange $x$ with the
successive labels of block $0$ in the rearranged tail. Each such label
occurred after $x$ in the original sequence, so the coroot value is
nonnegative. The interblock hypothesis makes it different from $1$.
The order inside each block is preserved. $\square$

**Lemma.** For a list $u$ of $n$ labels and a real parameter $\lambda$ on
the labels, give position $k\in\operatorname{Fin}(n)$ the parameter of
the label at that position. If an admissible interchange sends $u$ to
$v$, then the resulting coordinate functions differ by a transposition
of consecutive positions $i,j$. The coroot value at the initial
function is $\lambda(x)-\lambda(y)$, where $x,y$ are the exchanged
labels in their initial order.

**Proof.** Write $u=(p,x,y,q)$ and $v=(p,y,x,q)$ for the common preceding
and following lists $p,q$. With the positions indexed from zero, put
$i=|p|$ and $j=|p|+1$. The two values at those positions are exchanged,
and the values before $i$ and after $j$ are unchanged. Evaluation of
the initial function at $i,j$ gives the asserted difference.
$\square$

**Corollary.** Suppose a sequence of admissible interchanges takes
$u$ to $v$. Then there is such a sequence from the reversal of $v$
to the reversal of $u$.

**Proof.** An interchange $p,x,y,q\mapsto p,y,x,q$ gives the
interchange $q^{\rm rev}xyp^{\rm rev}\mapsto q^{\rm rev}yxp^{\rm rev}$.
The two interchanges have the same ordered pair $(x,y)$ and hence the
same coroot value. Apply this observation to the interchanges in
reverse order. $\square$

**Proposition.** Consider principal series on a common compact
realization $P$, with Lie algebra actions parametrized by the ordered
lists. Let $v_0$ be the common normalized spherical vector. Fix a
compact representation $V$. Suppose that each admissible interchange
has an intertwiner fixing $v_0$ and inducing a bijection on
$\operatorname{Hom}_K(V,P)$. Then any finite directed sequence of
these interchanges gives an intertwiner with the same properties.

**Proof.** For the empty sequence take the identity. Otherwise compose
the intertwiners in the order of the directed sequence. Intertwining
and preservation of $v_0$ are preserved by composition. The induced
multiplicity map is a composition of bijections. $\square$

**Proposition.** Let $A\colon P_0\to P_1$, $B\colon P_1\to P_2$,
and $C\colon P_2\to P_3$ be compact intertwiners, with $P_0,P_1$
smooth and locally finite for the compact group $K$. Let $V$ be a
smooth finite-dimensional compact representation. Suppose
postcomposition by $A$ is surjective and postcomposition by $C$
is injective on the respective multiplicity spaces of $V$. Then
$\operatorname{Hom}_K(V,\operatorname{im} B)$ and
$\operatorname{Hom}_K(V,\operatorname{im}(CBA))$ are linearly isomorphic.

**Proof.** Compact equivariant lifting along $T\colon P\twoheadrightarrow
\operatorname{im}T$ identifies the multiplicity space of the image with
the range of postcomposition by $T$. Postcomposition by $C$ is injective
on the range of postcomposition by $B$. Its image is the range of
postcomposition by $CBA$, since postcomposition by $A$ is surjective.
This gives the stated linear isomorphism. $\square$

The two-block reduction uses these interchanges on either side of the
intertwiner internal to the two Levi factors. [Vogan, Proposition 13.1
and Lemma 13.3](https://www.math.utah.edu/~ptrapa/math-library/vogan/vogan-GLn.pdf#page=38).
