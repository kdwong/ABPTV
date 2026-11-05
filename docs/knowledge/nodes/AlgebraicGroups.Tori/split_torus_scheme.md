---
id: tori.split_torus_scheme
title: Split tori as the existing group schemes
kind: definition
status: formalized
primary_topic: AlgebraicGroups.Tori
topics:
- AlgebraicGroups.Tori
uses:
- tori.split_torus
- affine_group_schemes.group_algebra_scheme
- affine_group_schemes.real_points_topology
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701; Definitions 1.6-1.7, pp. 704-705
  - artifact: conrad-reductive-group-schemes
    locator: Sections 1.1 and 5.1, split tori D(M) for finite free integer lattices
generality:
  reviewed: true
  prompt: Is splitness an actual group-scheme isomorphism to the existing split torus?
  verdict: The lattice is bundled and the isomorphism is in the existing category
    of group objects. No new group law or coordinate replacement is supplied.
tags:
- split-tori
- group-schemes
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.Tori.SplitTorusScheme
  - LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
  declarations:
  - Langlands.Tori.IsSplitTorus
  - Langlands.Tori.isSplitTorus_splitTorus
  - Langlands.Tori.IsSplitTorus.of_iso
  - Langlands.Tori.isSplitTorus_iff_of_iso
  - Langlands.Tori.IsTorusSplitBy
  - Langlands.Tori.IsTorusSplitBy.of_iso
  - Langlands.Tori.isTorusSplitBy_iff_of_iso
  - Langlands.Tori.splitTorusPresentation
  - Langlands.Tori.isSplitTorus_spec
  - Langlands.Tori.compactSubgroup_finite_and_sq_eq_one
  - Langlands.Tori.mem_connectedComponent_one_iff_exists_square
  - Langlands.Tori.eq_one_of_mem_connectedComponent_one_and_sq_eq_one
  - Langlands.Tori.simplyConnectedSpace_connectedComponent_one
  - Langlands.Tori.realPoints_mul_comm
  - Langlands.Tori.eq_of_comp_squareRealPoints
---

# Split tori as the existing group schemes

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; Definitions 1.6-1.7, pp. 704-705. This is standard algebraic background for the split algebraic tori and their character lattices used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $k$ be a field. A **lattice** means a finitely generated free abelian
group. For a lattice $M$, let $D_k(M)$ be the existing
[[node:affine_group_schemes.group_algebra_scheme|diagonalizable group scheme]]
$\operatorname{Spec}k[M]$, with its specified group law.

**Definition.** A group scheme $T$ over $k$ is a **split torus** if there
exist a lattice $M$ and an isomorphism of group schemes
$$
T\simeq D_k(M).
$$
If $E/k$ is a field extension, then $T$ is a **torus split by $E$** if
its actual base change $T_E$ is a split torus over $E$.

These definitions retain the existing split-torus construction, including
its group law. A coordinate-algebra characterization must be compared
with this group-scheme definition before it is used as an identification.

**Proposition.** For every lattice $M$, the existing $D_k(M)$ is a split
torus. Isomorphisms of group schemes preserve splitness and the property
of being split by a specified extension $E/k$.

**Proof.** The identity isomorphism supplies the first assertion.
Composition of the specified group-scheme isomorphisms gives the second.
Apply the actual pullback functor to an isomorphism to obtain the same
assertion after extension to $E$. $\square$

**Proposition.** Let $A$ be a commutative Hopf algebra over $k$ satisfying
the existing split-torus-algebra condition. Its canonical character
evaluation gives an isomorphism of bialgebras
$$
k[X^*(A)]\simeq A,
$$
where $X^*(A)$ is the existing character lattice. Consequently the existing
Hopf-spectrum group scheme of $A$ is a split torus, with its original
group law.

**Proof.** The split-torus-algebra condition states that canonical
character evaluation is bijective and that its character group is a
finite free integer lattice. The evaluation bialgebra homomorphism is
therefore an isomorphism. On the existing functors of points, precomposition
with this isomorphism and its inverse gives mutually inverse group homomorphisms, since
precomposition with a bialgebra homomorphism preserves convolution.
The fully faithful Yoneda functor gives the required isomorphism of the
existing group schemes. Its target is $D_k(X^*(A))$. $\square$

This proves the stated direction from the existing algebra predicate;
it does not assert an unproved converse or identify unrelated group laws.

**Proposition (compact subgroups on real points).** Let $T$ be a split
torus over $\mathbb R$, and let $H$ be a compact subgroup of $T(\mathbb R)$
for the [[node:affine_group_schemes.real_points_topology|regular-function
topology]]. Then $H$ is finite and $h^2=1$ for every $h\in H$.

**Proof.** A splitting identifies $T$ with $D_{\mathbb R}(L)$ for a
lattice $L$. This identification is a homeomorphism on real points,
since each direction is induced by an algebraic morphism. For $m\in L$,
the group-algebra element $e^m$ defines the continuous multiplicative
evaluation $\chi_m$ on the original real points. If $h\in H$ and
$|\chi_m(h)|>1$, the sequence
$|\chi_m(h^j)|=|\chi_m(h)|^j$ is unbounded, contrary to compactness.
Applying the same argument to $h^{-1}$ gives $|\chi_m(h)|=1$.
Thus $\chi_m(h^2)=1$ for all $m\in L$, so $h^2=1$ by the point
description of $D_{\mathbb R}(L)$. Evaluation on a finite basis of $L$
separates these points and takes values in a finite product of copies of
$\{1,-1\}$. Therefore $H$ is finite. This completes the proof. $\square$

**Proposition.** Let $T$ be a split torus over $\mathbb R$. The identity
component of $T(\mathbb R)$ equals $\{t^2:t\in T(\mathbb R)\}$. If an
element of this component has square one, it is the identity.

**Proof.** Identify the real points with the homomorphisms from the
character lattice to $\mathbb R^\times$. Evaluation at each character
is continuous and hence has positive values on the identity component.
For a point in that component, choose the positive square roots of its
values on a lattice basis. These values extend to a homomorphism from
the character lattice to $\mathbb R^\times$, whose square is the given
point. Conversely the square of any point has positive values on a
lattice basis. For each such value $r$, the function $s\mapsto\exp(s\log r)$
joins $1$ to $r$. Extending these values from the basis gives a continuous
path from the identity to the square. Finally, a positive real number
with square one equals one, so all character values of an involution in
the identity component equal one. $\square$

**Proposition.** The identity component of the real points of a split
torus over $\mathbb R$ is simply connected.

**Proof.** Let $p$ belong to the identity component and let $0\leq t\leq1$.
For a character $\chi$, assign to $\chi$ the value
$\exp((1-t)\log\chi(p))$. Since all the values $\chi(p)$ are positive,
this assignment is a homomorphism from the character lattice to
$\mathbb R^\times$, so it gives a real point of the torus. The assignment
is continuous in $(t,p)$ because each regular function is a finite
linear combination of characters. For fixed $p$ the resulting path
joins $p$ to the identity and stays in the identity component. This
defines a contraction of that component. $\square$

**Proposition (sign coordinates).** Let $T$ be a split real torus with
a presentation $T\simeq D_{\mathbb R}(L)$, and let $(b_i)_{i\in I}$ be a
basis of $L$. The subgroup of $T(\mathbb R)$ consisting of the points of
square one is isomorphic to $\{1,-1\}^{I}$ under the map
$t\mapsto(\chi_{b_i}(t))_{i\in I}$.

**Proof.** A real point of $D_{\mathbb R}(L)$ is a character
$L\to\mathbb R^\times$, and multiplication of points is pointwise
multiplication of characters. The character of a point of square one takes
values in $\{1,-1\}$. Every assignment of signs to the basis extends
uniquely to a character $L\to\{1,-1\}$. This character defines a real
point of square one and gives the inverse to the stated homomorphism.
$\square$

**Proposition (separation by square real points).** Let $T$ be a split
torus over $\mathbb R$. Its real-point group is abelian. If $X$ is an
affine scheme over $\mathbb R$ and two real morphisms $T\to X$ agree at
every point of the form $p^2$ with $p\in T(\mathbb R)$, they are equal.

**Proof.** Use a splitting $T\simeq D_{\mathbb R}(L)$. The real points
are lattice homomorphisms to $\mathbb R^\times$, with pointwise
multiplication, so they form an abelian group. Write $\chi_m$ for
evaluation on $e^m\in\mathbb R[L]$. The functions
$p\mapsto\chi_m(p)^2$ are multiplicative characters of $T(\mathbb R)$
with values in $\mathbb R^\times$. They are pairwise distinct. Indeed,
for $m\ne n$ choose an integral basis coordinate $\ell$ with
$\ell(m)\ne\ell(n)$. The point corresponding to the character
$x\mapsto 2^{\ell(x)}$ separates $\chi_m^2$ and $\chi_n^2$.
Dedekind's independence of characters implies that the functions
$p\mapsto\chi_m(p)^2$ are linearly independent over $\mathbb R$.
Therefore a regular function $\sum_m c_m e^m$ that vanishes on all
square points has all coefficients zero. Applying this to the
difference of the two pullbacks of each regular function on $X$
proves equality of the morphisms because $X$ is affine.
This completes the proof. $\square$
