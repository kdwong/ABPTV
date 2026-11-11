---
id: reductive_groups.unipotent_radical_definition
title: Unipotent algebraic groups and the unipotent radical
kind: definition
status: formalized
primary_topic: AlgebraicGroups.ReductiveGroups
topics:
- AlgebraicGroups.ReductiveGroups
uses:
- affine_group_schemes.comodule_definition
- affine_group_schemes.real_points_linear_representation
- affine_group_schemes.closed_normal_subgroups
- reductive_groups.geometric_borel_definition
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701, and Definition 4.1, pp. 709-710
  - artifact: milne-algebraic-groups-2022
    locator: Sections 6.45-6.46, p. 135, and Chapter 14(b), p. 280
generality:
  reviewed: true
  prompt: Are unipotence and greatestness stated for the actual algebraic group and its subgroup schemes?
  verdict: Rational representations use the original coordinate Hopf algebra; the radical condition retains closedness, smoothness, geometric connectedness, and normality on all test schemes. No existence theorem is asserted.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ReductiveGroups.UnipotentRadical
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMatrixRepresentation
  declarations:
  - Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup
  - Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup.isNilpotent_contraction
  - Langlands.ReductiveGroups.canonicalCoordinateHopfSpecIso
  - Langlands.RealCoveringGroups.isNilpotent_generalLinear_matrix_sub_one_map_of_unipotent
  - Langlands.RealCoveringGroups.isNilpotent_generalLinear_matrix_sub_one_of_unipotent
  - Langlands.RealCoveringGroups.isNilpotent_generalLinear_real_matrix_sub_one_of_unipotent
  - Langlands.RealCoveringGroups.isNilpotent_generalLinear_dualNumber_matrix_snd_of_unipotent
  - Langlands.RealCoveringGroups.isNilpotent_ad_of_unipotent_realPointDifferential
  - Langlands.ReductiveGroups.isUnipotentAlgebraicGroup_of_hopfSpec_fixedVectors
  - Langlands.ReductiveGroups.IsSmoothConnectedUnipotentSubgroup
  - Langlands.ReductiveGroups.IsUnipotentRadical
  - Langlands.ReductiveGroups.IsUnipotentRadical.isSmoothConnectedUnipotentSubgroup
  - Langlands.ReductiveGroups.IsUnipotentRadical.isNormal
  - Langlands.ReductiveGroups.IsUnipotentRadical.le_of_candidate
  - Langlands.ReductiveGroups.IsUnipotentRadical.unique
---

# Unipotent algebraic groups and the unipotent radical

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701, and [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710. This is standard algebraic background for the unipotent radical of the chosen Borel subgroup used in these passages. ABPTV does not supply the general definition or proof given here; the original textbook sources below remain the primary references for that general statement.

Let $k$ be a field and let $\mathbf H$ be an affine algebraic group over $k$.
A rational representation of $\mathbf H$ is a right comodule over its
coordinate Hopf algebra $k[\mathbf H]$. A vector $v$ in such a comodule
with coaction $\rho$ is fixed if $\rho(v)=v\otimes 1$.

**Definition.** The group $\mathbf H$ is **unipotent** if every nonzero
finite-dimensional rational representation has a nonzero fixed vector.

**Proposition.** Let $\mathbf H$ be unipotent, let $(V,\rho)$ be a
finite-dimensional rational representation of $\mathbf H$, and let
$\ell:k[\mathbf H]\to k$ be a linear functional with $\ell(1)=0$.
Then the [[node:affine_group_schemes.comodule_definition|contraction]]
$T=(\operatorname{id}_V\otimes\ell)\rho$ is nilpotent.

**Proof.** Induct on $\dim_k V$. If $V\ne0$, choose a nonzero fixed vector
$v$. The operator $T$ kills $kv$ since $T(v)=\ell(1)v=0$. The quotient
$V/kv$ inherits a coaction, and its contraction by $\ell$ is the induced
operator of $T$. By induction this induced operator is nilpotent. Thus
some power $T^d$ has image in $kv$, and $T^{d+1}=0$. $\square$

**Corollary.** Let $\mathbf H$ be a unipotent real algebraic group and let
$f:\mathbf H\to\operatorname{GL}_n$ be a morphism of group schemes. For
every commutative real algebra $B$, every $g\in\mathbf H(B)$, and every
$\mathbb R$-linear functional $\lambda:B\to\mathbb R$, the real matrix
obtained by applying $\lambda$ entrywise to $f(g)-I_n$ is nilpotent. In
particular, $f(g)-I_n$ is nilpotent for a real point $g$. For a point over
the real dual numbers, the infinitesimal matrix of $f(g)$ is nilpotent.

**Proof.** Let $m_{ij}$ be the
[[node:affine_group_schemes.real_points_linear_representation|coordinate entries]]
of $f$, and let $\chi$ be evaluation at $g$. On the standard basis $(e_i)$,
the coaction is $e_j\mapsto\sum_i e_i\otimes m_{ij}$. The coproduct and
counit identities for the $m_{ij}$ give the two coaction axioms. The
functional $\lambda\circ\chi-\lambda(1)\epsilon$ vanishes at the unit,
where $\epsilon$ is the counit. Its contraction has matrix with entries
$\lambda(f(g)_{ij}-(I_n)_{ij})$, so the proposition gives nilpotence.
Use the identity functional for real points and extraction of the
infinitesimal coefficient for dual-number points. $\square$

**Proposition.** Let \(\mathbf H\) be a unipotent real algebraic group, let
\(\rho\colon \mathbf H\to\mathrm{GL}_n\) be an algebraic representation, and
let \(B\) be a commutative real algebra. For every \(x\in \mathbf H(B)\),
the matrix \(M=\rho(x)-1\) satisfies \(M^n=0\).

**Proof.** Let \(b_1,\ldots,b_s\) be a real basis of the subspace
of \(B\) spanned by the entries of \(M\). Extend each coordinate
functional on this subspace to a real linear functional
\(\ell_j\colon B\to\mathbb R\). Define the matrix
\(P(T)=\sum_{j=1}^{s}T_j\,\ell_j(M)\) over
\(\mathbb R[T_1,\ldots,T_s]\), where each \(\ell_j\) is applied
entrywise. For every \(t\in\mathbb R^s\), \(P(t)\) is obtained by
applying the real linear functional \(\sum_j t_j\ell_j\) to the
entries of \(M\), so \(P(t)\) is nilpotent by the preceding
contraction criterion. Its characteristic polynomial is \(X^n\),
and Cayley–Hamilton gives \(P(t)^n=0\). Therefore every entry of
\(P(T)^n\) vanishes as a polynomial over \(\mathbb R\). Evaluation
at \(T_j=b_j\) yields \(M^n=0\).
\(\square\)

**Corollary.** Let $\mathbf H$ and $\mathbf G$ be smooth real affine
algebraic groups, with $\mathbf H$ unipotent, and let
$f:\mathbf H\to\mathbf G$ be a morphism of group schemes. If $X$ belongs to
the Lie algebra of $\mathbf H(\mathbb R)$, then
$\operatorname{ad}(df(X))$ is nilpotent on the Lie algebra of
$\mathbf G(\mathbb R)$.

**Proof.** Choose a closed immersion $j:\mathbf G\to\operatorname{GL}_n$.
The differential $dj$ is injective. By the comparison with dual-number
evaluation for the matrix representation $j\circ f$, the matrix
$dj(df(X))$ is nilpotent. Commutation with a nilpotent matrix is a
nilpotent operator, since left and right multiplication by that matrix
are commuting nilpotent operators. The differential $dj$ intertwines
$\operatorname{ad}(df(X))$ with this commutator operator. Its injectivity
gives the assertion. $\square$

**Proposition.** Suppose every commutative Hopf algebra whose spectrum is
isomorphic to $\mathbf H$ as a group scheme satisfies the fixed-vector
condition for its finite-dimensional right comodules. Then $\mathbf H$
is unipotent.

**Proof.** The canonical affine isomorphism
$\mathbf H\simeq\operatorname{Spec}k[\mathbf H]$ is an isomorphism of
group schemes when $k[\mathbf H]$ is given its coordinate Hopf structure.
Indeed, the coproduct and counit are the pullbacks of multiplication
and the identity section under this isomorphism. The hypothesis applies
to this realization, which gives the defining fixed-vector condition for
$\mathbf H$. $\square$

**Definition.** A closed subgroup scheme $\mathbf U\subseteq\mathbf H$
satisfies the **unipotent-radical condition** if it is smooth,
geometrically connected, normal, and unipotent, and every closed subgroup scheme
with these four properties is contained in $\mathbf U$.

**Proposition.** A subgroup satisfying the unipotent-radical condition is
unique. Every smooth geometrically connected closed normal unipotent
subgroup is contained in it.

**Proof.** The inclusion is the defining greatestness condition. If two
subgroups satisfy that condition, each is contained in the other.
Antisymmetry of the subobject order gives equality. $\square$

Over $\mathbb R$ this is the usual smooth connected unipotent radical.
Its existence and its compatibility with extension of the ground field
are separate theorems.
