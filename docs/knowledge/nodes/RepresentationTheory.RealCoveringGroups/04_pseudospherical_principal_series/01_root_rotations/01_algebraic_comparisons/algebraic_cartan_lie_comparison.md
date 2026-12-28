---
id: unitary_shimura.algebraic_cartan_lie_comparison
title: Algebraic Cartan subgroups and their real Lie roots
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_involutions
- unitary_shimura.cartan_fixed_lie_structure
- unitary_shimura.lie_group_differential
- unitary_shimura.real_points_lie_structure
- conjugacy_classes.adjoint_action
- affine_group_schemes.real_points_closed_immersion
- affine_group_schemes.real_points_linear_representation
- tori.split_torus_scheme
- reductive_groups.split_maximal_torus_definition
- unitary_shimura.lie_group_exponential
- unitary_shimura.covering_subgroups
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 4.1 and the notation preceding equation (4.3), pp. 709-710
  - artifact: milne-shimura-varieties-2005
    locator: Cartan involutions, Theorem 1.16, Example 1.17(c), Proposition 1.18 and Remark 1.19, pp. 274-276
  - artifact: milne-algebraic-groups-2022
    locator: Paragraphs 10.19-10.20, pp. 191-193, Corollary 17.84 and Theorem 17.93, pp. 379-382, and Section 21a, especially Theorem 21.11(b), pp. 424-429
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.DiagonalExponentialTorus
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedTorus
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanPositivity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointComparison
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AlgebraicCartanWeights
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanEmbedded
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricTorusZeroWeight
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanLieComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
  declarations:
  - Langlands.RealCoveringGroups.exists_closedSplitTorus_of_diagonalExponential
  - Langlands.RealCoveringGroups.exists_orderedCocharacter_of_real_diagonalExponential
  - Langlands.RealCoveringGroups.mem_maximalTorus_of_diagonalExponential
  - Langlands.RealCoveringGroups.regular_eq_zero_of_eval_complexified_squareRealPoints
  - Langlands.RealCoveringGroups.mem_realTorus_of_diagonalExponential
  - Langlands.RealCoveringGroups.isClosedImmersion_complexifiedMatrixRepresentation
  - Langlands.RealCoveringGroups.complexifiedMatrixRepresentation_apply_realPoint
  - Langlands.RealCoveringGroups.exists_closedImmersion_complexifiedMatrixRepresentation_conj
  - Langlands.RealCoveringGroups.matrixLieDifferential_neg_transpose
  - Langlands.RealCoveringGroups.posDef_derived_cartanForm_of_inner
  - Langlands.RealCoveringGroups.torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight
  - Langlands.RealCoveringGroups.torusDifferential_bijOn_algebraicRoots_and_finrank_of_zero_weight
  - Langlands.RealCoveringGroups.realPointsMap_mem_center_iff_adjoint_weights
  - Langlands.RealCoveringGroups.realPointsMap_cocharacter_neg_one_central_ne_one
  - Langlands.RealCoveringGroups.exists_lieGroup_borelThetaIntersection_prescribed
  - Langlands.RealCoveringGroups.exists_element_centralizer_eq_of_weight_decomposition
  - Langlands.RealCoveringGroups.exists_element_centralizer_eq_of_splitCartan
  - Langlands.RealCoveringGroups.mem_range_torusDifferential_iff_lieBracket_zero_of_geometricMaximality
  - Langlands.RealCoveringGroups.exists_splitCartan_lie_comparison
  - Langlands.RealCoveringGroups.cartanInvolution_inverts_splitCartan
  - Langlands.RealCoveringGroups.compactCartanIntersection_mulEquiv_signs
generality:
  reviewed: true
  prompt: Does this assertion supply the original algebraic Cartan and roots in the reductive scope of Section 4?
  verdict: The original torus has its embedded Lie structure in every prescribed compatible finite-dimensional real Lie structure. Geometric maximality identifies the zero adjoint weight with the image of the torus differential. The compact real form gives centrality of the solvable radical and positivity of the twisted derived Killing form. Differentiation bijects the original algebraic roots with the Lie roots and identifies their spaces, which are one dimensional in the derived ideal.
---

# Algebraic Cartan subgroups and their real Lie roots

This is Comparison A1.1 in the Section 4 proof. It states the algebraic-to-Lie comparison needed before the proved normalization theorem can be applied.

Let $`\mathbf G`$ be a connected split reductive algebraic group over $`\mathbb R`$. Equip $`G=\mathbf G(\mathbb R)`$ with its usual topology and the prescribed compatible finite-dimensional real Lie group structure. Let $`\theta`$ be a Cartan involution of $`G`$. Let $`\mathbf B`$ be a real Borel subgroup and $`\mathbf A`$ a split maximal torus such that

$$
A=B\cap\theta(B),\qquad A=\mathbf A(\mathbb R),\quad B=\mathbf B(\mathbb R).
$$

Write $`\mathfrak g=\mathrm{Lie}(G)`$ and $`\vartheta=d\theta_1`$.

The term Cartan involution is used in the algebraic reductive sense: $`\theta`$ is the restriction of an involutive real algebraic automorphism $`\boldsymbol\theta`$ of $`\mathbf G`$ for which the group

$$
\lbrace g\in\mathbf G(\mathbb C):\boldsymbol\theta(g)=\overline g\rbrace
$$

is compact; the bar denotes complex conjugation. By the standard faithful linear realization theorem, one may choose a finite-dimensional real vector space $`V`$, a positive definite inner product on $`V`$, and a faithful algebraic representation $`\rho:\mathbf G\hookrightarrow\mathrm{GL}(V)`$ for which

$$
\rho(\theta(g))=\bigl(\rho(g)^*\bigr)^{-1}\qquad(g\in G).
$$

Here $`T^*`$ denotes the adjoint of an endomorphism $`T`$ of $`V`$. The definition and the faithful realization are given in [Milne, *Introduction to Shimura Varieties*, Theorem 1.16 and Example 1.17(c)](https://www.jmilne.org/math/xnotes/svi2005.pdf). This convention includes the action on the central torus and all real components.

**Theorem.** The following assertions hold.

1. The original subgroup $`A`$ has its canonical embedded Lie subgroup structure, and its inclusion $`j:A\hookrightarrow G`$ is smooth. Its differential identifies $`\mathrm{Lie}(A)`$ with a splitting Cartan subalgebra $`\mathfrak a\subseteq\mathfrak g`$. Here a splitting Cartan subalgebra means a nilpotent self-normalizing Lie subalgebra whose adjoint action on $`\mathfrak g`$ is triangularizable over $`\mathbb R`$.
2. The solvable radical of $`\mathfrak g`$ equals its center. Put $`D=[\mathfrak g,\mathfrak g]`$ and let $`B_D`$ be the intrinsic Killing form of $`D`$. The restriction of $`\vartheta`$ to $`D`$ is an involution, the form

   $`\displaystyle (X,Y)\longmapsto-B_D(X,\vartheta Y)`$

   is positive definite, and $`\vartheta(h)=-h`$ for every $`h\in\mathfrak a`$.
3. Differentiation of real-point characters gives a bijection from the algebraic roots of $`(\mathbf G,\mathbf A)`$ to the nonzero Lie roots of $`(\mathfrak g,\mathfrak a)`$. For an algebraic root $`\alpha`$, write $`\dot\alpha=d(\alpha_{\mathbb R})_1`$, transported to $`\mathfrak a`$ by $`dj_1`$. Its root space is

   $`\displaystyle \mathfrak g_{\dot\alpha} =\lbrace X\in\mathfrak g:[h,X]=\dot\alpha(h)X \text{ for every }h\in\mathfrak a\rbrace.`$

   This space is one dimensional and lies in $`D`$.

**Role in the proof.** These conclusions supply the hypotheses of
[[node:unitary_shimura.ambient_cartan_root_normalization|normalization in the original ambient Lie Cartan]].
That theorem constructs the derived Cartan $`\mathfrak a\cap D`$ and the normalized Lie homomorphisms. The present assertion does not identify the resulting Lie coroot with the differential of the original algebraic coroot; that is Comparison A1.2.

The statements in Section 1 concerning a split simply connected almost-simple group have a narrower scope. They do not by themselves establish this reductive assertion.

## Proof

**Proof.** By the [[node:unitary_shimura.real_points_lie_structure|real-point Lie comparison]], the algebraic tangent Lie algebra at the identity is naturally isomorphic to the Lie algebra of the real-point group. The closed immersion $`\mathbf A\hookrightarrow\mathbf G`$ gives a smooth embedded subgroup $`A\hookrightarrow G`$. For a prescribed compatible Lie structure on $`G`$, the identity between the two real Lie group structures is a continuous group isomorphism and therefore a Lie group isomorphism.

Use $`d\rho_1`$ to identify $`\mathfrak g`$ with its faithful image in $`\mathrm{End}_{\mathbb R}(V)`$. Differentiating the displayed Cartan identity gives

$$
\vartheta(X)=-X^*\qquad(X\in\mathfrak g).
$$

In particular, $`\mathfrak g`$ is stable under adjoints. Put $`Q(X,Y)=\mathrm{tr}(XY^*)`$. The restriction of $`Q`$ to $`\mathfrak g`$ is a positive definite inner product. Cyclic invariance of trace gives

$$
Q([X,Y],Z)=Q(Y,[X^*,Z])\qquad(X,Y,Z\in\mathfrak g).
$$

Consequently, the $`Q`$-orthogonal complement of every Lie ideal of $`\mathfrak g`$ is again a Lie ideal.

By induction on dimension, $`\mathfrak g`$ is an orthogonal direct sum of minimal nonzero ideals. Distinct summands commute, since their bracket lies in their intersection. Any ideal of a summand is therefore an ideal of $`\mathfrak g`$. Each summand is thus either simple and nonabelian, or abelian and central. It follows that

$$
\mathfrak g=\mathfrak z(\mathfrak g)\oplus D,
$$

where $`D`$ is semisimple, and that the solvable radical equals $`\mathfrak z(\mathfrak g)`$.

The ideal $`D`$ is stable under $`\vartheta`$ and under adjoints. With respect to $`Q|_D`$, the adjoint of $`\mathrm{ad}_D X`$ is $`\mathrm{ad}_D(X^*)`$. Therefore

$$
-B_D(X,\vartheta X)
=\mathrm{tr}_D\bigl(\mathrm{ad}_D X\thinspace
                    (\mathrm{ad}_D X)^*\bigr)>0
\qquad(0\ne X\in D).
$$

The inequality holds because a nonzero element of the semisimple algebra $`D`$ has nonzero adjoint endomorphism. The form is symmetric because $`\vartheta`$ is involutive and preserves $`B_D`$. This proves the asserted positivity and involutivity on $`D`$.

For an algebraic character $`\alpha`$ of $`\mathbf A`$, let $`W_\alpha`$ denote the subspace of the algebraic tangent Lie algebra on which the algebraic adjoint action of $`\mathbf A`$ is multiplication by $`\alpha`$. The algebraic roots are the nontrivial characters for which $`W_\alpha\ne0`$. This weight condition can be tested on the real points of $`\mathbf A`$. Indeed, after evaluation against any real linear functional on the tangent Lie algebra, it is an equality of regular functions on the split torus. A Laurent polynomial that vanishes on all squares of real torus points is zero. The algebraic root decomposition and the one-dimensionality of its nonzero summands give

$$
\mathfrak g=\mathfrak a\oplus
      \bigoplus_{\alpha\in\Phi(\mathbf G,\mathbf A)}W_\alpha,
\qquad \dim_{\mathbb R}W_\alpha=1;
$$

see [Milne, *Algebraic Groups*, Corollary 17.84 and §21a, especially Theorem 21.11(b)](https://www.jmilne.org/math/Books/iAG2022.pdf). Under $`\mathbf A\simeq\mathbb G_m^r`$, a character has the form $`t\mapsto\prod_jt_j^{m_j}`$ and its differential is $`h\mapsto\sum_jm_jh_j`$. Differentiation is therefore injective on characters. Differentiating the adjoint weight equations proves

$$
[h,X]=\dot\alpha(h)X
\qquad(h\in\mathfrak a,\space X\in W_\alpha).
$$

The direct sum and the distinctness of these differentials show that these are exactly the nonzero Lie roots and that $`W_\alpha=\mathfrak g_{\dot\alpha}`$. If $`X\in W_\alpha`$, choose $`h\in\mathfrak a`$ with $`\dot\alpha(h)\ne0`$. Then $`X=\dot\alpha(h)^{-1}[h,X]\in D`$.

The subalgebra $`\mathfrak a`$ is abelian and acts diagonally on this decomposition. If $`X`$ normalizes $`\mathfrak a`$, its nonzero root components vanish: the component in $`W_\alpha`$ of $`[h,X]\in\mathfrak a`$ is $`\dot\alpha(h)X_\alpha`$, and one can choose $`h`$ with $`\dot\alpha(h)\ne0`$. Thus the normalizer of $`\mathfrak a`$ is $`\mathfrak a`$. Hence $`\mathfrak a`$ is a splitting Cartan subalgebra.

Finally, $`\theta(A)=A`$ follows from $`A=B\cap\theta(B)`$, so $`\mathfrak a`$ is stable under $`\vartheta`$ and under adjoints in the faithful representation. Every element of $`\mathfrak a`$ acts on $`V`$ with real eigenvalues, because $`\mathbf A`$ is split. For $`h\in\mathfrak a`$, the element $`h+\vartheta(h)=h-h^*`$ is both skew-adjoint and an element of $`\mathfrak a`$. A skew-adjoint real endomorphism with only real eigenvalues is zero. Therefore $`\vartheta(h)=-h`$ for every $`h\in\mathfrak a`$. This completes the proof. $`\square`$

**Corollary.** The restriction of $`\boldsymbol\theta`$ to $`\mathbf A`$ is inversion. Put $`K=G^\theta=\lbrace g\in G:\theta(g)=g\rbrace`$. If $`r=\dim\mathbf A`$, then

$$
M=A\cap G^\theta=A[2]\simeq\lbrace\pm1\rbrace^r,
\qquad A[2]=\lbrace a\in A:a^2=1\rbrace.
$$

In particular, $`M`$ and its inverse image under a double covering are finite.

**Proof.** The [[node:unitary_shimura.cartan_fixed_lie_structure|compactness assertion of Comparison A1.3]]
gives compactness of $`K`$ from the definition of a Cartan involution. The original closed immersion
$`i:\mathbf A\hookrightarrow\mathbf G`$ induces a
[[node:affine_group_schemes.real_points_closed_immersion|closed embedding]]
on real points, so the inverse image of $`K`$ on the split torus is compact.
By the [[node:tori.split_torus_scheme|compact subgroup proposition for split tori]],
it is finite and consists of elements of square one. Its image is $`M`$,
so $`M\subseteq A[2]`$.

Consider the real algebraic morphism
$`n:\mathbf A\to\mathbf G`$ given by $`n(a)=i(a)\boldsymbol\theta(i(a))`$.
The involution preserves the real subgroup $`A=B\cap\theta(B)`$.
Since $`A`$ is abelian, $`i(a)\theta(i(a))`$ is fixed by $`\theta`$ and belongs
to $`A`$ for every $`a\in\mathbf A(\mathbb R)`$. Thus $`n(a)\in M`$ and
$`n(a^2)=n(a)^2=1`$. The
[[node:tori.split_torus_scheme|separation theorem for square real points]]
now implies that $`n`$ is the constant identity morphism. Hence
$`\boldsymbol\theta\circ i`$ equals inversion composed with $`i`$.
It follows that $`M=A[2]`$. A basis of the character lattice with $`d`$ elements
identifies $`\mathbf A`$ with $`\mathbb G_m^d`$, an open subscheme of affine
$`d`$-space, so $`d=r`$. Evaluation on this basis identifies $`M`$ with $`\lbrace\pm1\rbrace^r`$ by the
[[node:tori.split_torus_scheme|sign-coordinate proposition for split tori]].
The [[node:unitary_shimura.covering_subgroups|finite inverse-image corollary]]
gives finiteness of the covering preimage. This completes the proof. $`\square`$

## A regular element of the Cartan subalgebra

**Corollary.** Under the hypotheses of the theorem, there exists $`H\in\mathfrak a`$ whose centralizer in $`\mathfrak g`$ is $`\mathfrak a`$.

**Proof.** Choose $`H`$ outside the kernels of the finitely many nonzero roots of $`\mathfrak a`$. The root decomposition in the theorem gives

$$
\ker(\mathrm{ad}H)
=\mathfrak a\oplus\bigoplus_{\dot\alpha(H)=0}\mathfrak g_{\dot\alpha}
=\mathfrak a.
$$

Such an $`H`$ exists because a finite union of proper linear subspaces does not cover a finite-dimensional real vector space. $`\square`$

## Diagonal exponential families

The following propositions give the algebraic argument for the zero-weight comparison. They are independent of the preceding proof by the algebraic root decomposition.

**Proposition (algebraic containment).** Let $`V`$ be a real vector space, let $`w_1,\ldots,w_n:V\to\mathbb C`$ be real-linear maps, and let $`\mathbf H`$ be a closed algebraic subgroup of $`\mathrm{GL}_{n,\mathbb C}`$. Suppose

$$
d(v)=\mathrm{diag}(\exp(w_1(v)),\ldots,\exp(w_n(v)))
\in\mathbf H(\mathbb C)
\qquad(v\in V).
$$

There is a closed split torus $`\mathbf T\subseteq\mathbf H`$ in which the set $`\lbrace d(v):v\in V\rbrace`$ is Zariski dense. If this set contains a Zariski-dense subset of a maximal torus $`\mathbf P`$ of $`\mathbf H`$, then $`\mathbf T=\mathbf P`$.

**Proof.** Let $`M`$ be the subgroup of $`\mathrm{Hom}_{\mathbb R}(V,\mathbb C)`$ generated by the $`w_i`$. This group is a finitely generated free abelian group. The split torus with coordinate algebra $`\mathbb C[M]`$ maps to $`\mathrm{GL}_{n,\mathbb C}`$ by the diagonal characters indexed by $`w_1,\ldots,w_n`$. This map is a closed immersion: the matrix coordinates and inverse determinant generate the monomials associated to every $`w_i`$ and $`-w_i`$, hence generate $`\mathbb C[M]`$.

For $`v\in V`$, define the point $`p_v`$ by $`e^m(p_v)=\exp(m(v))`$, where $`e^m`$ is the monomial indexed by $`m\in M`$. Distinct $`m\in M`$ give distinct characters of the additive group $`V`$: equality of their exponentials implies equality of their derivatives along every real line. Distinct group characters are linearly independent. Thus the points $`p_v`$ are Zariski dense in the torus. Every equation defining $`\mathbf H`$ vanishes on these points, so the closed immersion factors through $`\mathbf H`$. If a Zariski-dense subset of $`\mathbf P`$ lies in this torus, then $`\mathbf P\subseteq\mathbf T`$; maximality gives equality. $`\square`$

**Proposition (real weights and an ordered cocharacter).** Let $`w_1,\ldots,w_n\in\mathbb R`$, and let $`\mathbf H`$ be a closed algebraic subgroup of $`\mathrm{GL}_{n,\mathbb R}`$ containing

$$
\mathrm{diag}(e^{tw_1},\ldots,e^{tw_n})
\qquad(t\in\mathbb R).
$$

There is a closed split torus $`\mathbf T\subseteq\mathbf H`$ containing these points. If $`w_i=w_j`$, the $`i`$-th and $`j`$-th diagonal coordinate functions on $`\mathbf T`$ agree. Moreover, $`\mathbf T`$ admits a cocharacter $`\lambda:\mathbb G_{m,\mathbb R}\to\mathbf T`$ whose diagonal weights $`a_1,\ldots,a_n\in\mathbb Z`$ satisfy

$$
a_i<a_j\quad\Longleftrightarrow\quad w_i<w_j.
$$

**Proof.** Apply the preceding construction over $`\mathbb R`$ to the subgroup $`M\subseteq\mathbb R`$ generated by the $`w_i`$, using the characters $`t\mapsto e^{tm}`$. Equal weights determine the same monomial in $`\mathbb R[M]`$, which proves the equality of coordinate functions over every commutative real algebra.

The inclusion $`M\hookrightarrow\mathbb R`$ extends to a linear functional on $`M\otimes_{\mathbb Z}\mathbb R`$. The finitely many inequalities $`\ell(w_i)<\ell(w_j)`$ for $`w_i<w_j`$ define a nonempty open subset of its dual. With respect to an integral basis of $`M`$, choose a rational point in this open set and multiply by a common positive denominator. This gives a homomorphism $`\ell:M\to\mathbb Z`$ satisfying all the inequalities. The corresponding cocharacter of the split torus has weights $`a_i=\ell(w_i)`$. Equality of original weights implies equality of the corresponding integers; reversing a strict inequality gives the converse implication. $`\square`$

**Lemma (density and real descent).** Let $`\mathbf A`$ be a split real torus. The scalar extensions of the squares of $`\mathbf A(\mathbb R)`$ are Zariski dense in $`\mathbf A_{\mathbb C}`$. If $`\mathbf A`$ is a closed subgroup of a real affine algebraic group $`\mathbf G`$, and a real point $`g\in\mathbf G(\mathbb R)`$ has scalar extension in $`\mathbf A_{\mathbb C}(\mathbb C)`$, then $`g\in\mathbf A(\mathbb R)`$.

**Proof.** In split coordinates, the real squares are $`(\mathbb R_{>0})^r`$. A complex Laurent polynomial vanishing on this set is zero: multiply by a monomial and apply the vanishing criterion for a polynomial on a nonempty real open set, separately to its real and imaginary parts. This proves density. For the second assertion, each real function in the defining ideal of $`\mathbf A`$ vanishes at $`g`$ after inclusion into $`\mathbb C`$. Injectivity of $`\mathbb R\hookrightarrow\mathbb C`$ gives its vanishing over $`\mathbb R`$. $`\square`$

**Proposition (the zero-weight space).** Under the hypotheses and notation of the theorem, the centralizer of $`\mathfrak a`$ in $`\mathfrak g`$ is $`\mathfrak a`$.

**Proof.** Use the faithful realization in which $`\vartheta(X)=-X^*`$. The subalgebra $`\mathfrak a`$ is stable under $`\vartheta`$, and its elements have real eigenvalues because $`\mathbf A`$ is split. For $`h\in\mathfrak a`$, the element $`h+\vartheta(h)=h-h^*`$ is skew-adjoint and has real eigenvalues, so it vanishes. Thus every element of $`\mathfrak a`$ is self-adjoint and $`\vartheta|_{\mathfrak a}=-1`$.

Suppose $`X`$ centralizes $`\mathfrak a`$. Its components $`X_+=(X+\vartheta X)/2`$ and $`X_-=(X-\vartheta X)/2`$ also centralize $`\mathfrak a`$. For either component $`Y`$, the endomorphisms in $`\mathfrak a+\mathbb RY`$ commute and are normal over $`\mathbb C`$: the elements of $`\mathfrak a`$ are self-adjoint, and $`Y`$ is either self-adjoint or skew-adjoint. They are therefore simultaneously diagonalizable over $`\mathbb C`$. In that basis the exponentials of $`\mathfrak a+\mathbb RY`$ form a diagonal exponential family to which the algebraic containment proposition applies inside the complexification of the faithfully embedded group.

This family contains the scalar extensions of all squares of real torus points. Indeed, in split coordinates these squares have positive coordinates, so each is the exponential of an element of $`\mathrm{Lie}(A)`$; naturality of the exponential identifies its image with the exponential of an element of $`\mathfrak a`$. The density lemma and maximality of $`\mathbf A_{\mathbb C}`$ therefore imply that the whole family lies in $`\mathbf A_{\mathbb C}`$. By real descent, $`\exp(tY)\in A`$ for every real $`t`$. Since the original inclusion $`A\hookrightarrow G`$ is a smooth embedding, this curve is smooth as an $`A`$-valued curve. Differentiation at zero gives $`Y\in\mathfrak a`$. Hence both components, and therefore $`X`$, belong to $`\mathfrak a`$. The reverse inclusion follows from commutativity of $`A`$. $`\square`$

**Proposition.** Let $`\mathbf G`$ be an affine real algebraic group whose
real-point Lie group $`G`$ is connected, let $`\mathbf T`$ be a split real
torus, and let $`j:\mathbf T\to\mathbf G`$ be an algebraic group homomorphism.
An adjoint weight of $`\mathbf T`$ is a character occurring in its action on
$`\mathrm{Lie}(G)`$ through $`j`$. For $`t\in\mathbf T(\mathbb R)`$, the
element $`j(t)`$ is central if and only if every nontrivial adjoint weight
takes the value $`1`$ at $`t`$. Suppose further that $`j`$ is a closed immersion
and that a cocharacter $`c`$ of $`\mathbf T`$ has even pairing with every adjoint
weight and odd pairing with some character of $`\mathbf T`$. Then $`j(c(-1))`$
is central and differs from $`1`$.

**Proof.** The Lie algebra is the sum of its adjoint weight spaces. Thus
the indicated character condition is equivalent to the identity action
of $`t`$ on the Lie algebra. On the connected group $`G`$, conjugation by $`j(t)`$
is the identity if and only if its differential is the identity. For the
cocharacter assertion, the integer pairing $`\langle\chi,c\rangle`$ is the
exponent of $`\chi\circ c`$, so $`\chi(c(-1))=(-1)^{\langle\chi,c\rangle}`$.
The even pairings imply centrality. The odd pairing distinguishes $`c(-1)`$
from the identity, and $`j`$ is injective on real points. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DiagonalExponentialTorus.lean#L364) includes supplementary proofs for this entry.
