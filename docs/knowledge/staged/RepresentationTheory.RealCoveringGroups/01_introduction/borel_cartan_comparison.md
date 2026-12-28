---
id: unitary_shimura.borel_cartan_comparison
title: Borel subgroups, Cartan subgroups, and positive Lie roots
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.real_points_lie_structure
- root_data.derived_cartan
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.ambient_cartan_root_normalization
- unitary_shimura.algebraic_cartan_lie_comparison
- unitary_shimura.imaginary_parameter_centralizer
- unitary_shimura.cocharacter_conjugation
- unitary_shimura.root_endpoint_and_weyl_comparisons
- reductive_groups.geometric_borel_definition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelLieComparison
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AdjacentRootBrackets
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SolvableRootExclusion
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClosedRootSetCartanElement
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SolvableCartanRoots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedTorus
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelRegularity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelClosedness
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelFiltration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.OriginalCompatibleTorus
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexMatrixExponentialMembership
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelCartanIntersection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricMaximalityFromCentralizer
  declarations:
  - Langlands.RealCoveringGroups.monoidHom_range_le_of_homLieDifferential_range_le
  - Langlands.RealCoveringGroups.monoidHom_eq_one_of_homLieDifferential_range_le_solvable
  - Langlands.RealCoveringGroups.not_rankOne_generators_mem_solvable_differential_range
  - Langlands.RealCoveringGroups.sum_pairingIn_pos_of_closedRootSet
  - Langlands.RealCoveringGroups.lieSubalgebra_eq_cartan_sup_iSup_rootSpace
  - Langlands.RealCoveringGroups.exists_rootSpace_lie_ne_zero_of_add
  - Langlands.RealCoveringGroups.rootSpace_le_lieSubalgebra_of_add
  - Langlands.RealCoveringGroups.not_opposite_rootSpaces_le_solvable_differential_range
  - Langlands.RealCoveringGroups.exists_cartan_pos_of_closedRootSet
  - Langlands.RealCoveringGroups.exists_regular_cartan_pos_of_closedRootSet
  - Langlands.RealCoveringGroups.exists_regular_cartan_differential_range_le_positiveRootSpaces
  - Langlands.RealCoveringGroups.baseChangeSubgroup_complex_mono
  - Langlands.RealCoveringGroups.subgroupScheme_le_of_complexification_le
  - Langlands.RealCoveringGroups.isSmoothConnectedSolvableSubgroup_complexification
  - Langlands.RealCoveringGroups.eq_geometricBorel_of_le_of_isSolvable_complexPoints
  - Langlands.RealCoveringGroups.isSolvable_realPoints_of_geometricBorel
  - Langlands.RealCoveringGroups.smooth_geometricallyConnected_of_geometricBorel
  - Langlands.RealCoveringGroups.isClosedSubgroupScheme_of_geometricBorel
  - Langlands.RealCoveringGroups.exists_geometricBorel_filtration_splitTorus_projection
  - Langlands.RealCoveringGroups.exists_complexPoint_of_real_matrixExponential
  - Langlands.RealCoveringGroups.borelThetaIntersection_geometricBorel_eq_stable_splitTorus
  - Langlands.RealCoveringGroups.isGeometricMaximalTorus_of_eq_algebraicRealPointCentralizer
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 1, p. 701; Definition 4.1, pp. 709-710; equation (4.3), p. 710
generality:
  reviewed: true
  prompt: Is this an explicit existence or comparison assertion, rather than a consequence supplied by a conditional definition?
  verdict: The full stated scope remains a theorem goal without a Lean witness.
verification: {}
---

# Borel subgroups, Cartan subgroups, and positive Lie roots

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Section 1, p. 701; [Definition 4.1](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 709-710; equation (4.3), p. 710. The paper uses the intersections of the Borel subgroup and its Cartan transform and the resulting split-root decomposition. This entry states the structural comparisons implicit in that setup; it is not a separately numbered theorem of ABPTV.

Use the algebraic group, actual real points, Cartan involution $`\theta`$, and real Borel subgroup $`\mathbf B`$ of [[node:unitary_shimura.notation|the notation definition]]. Put $`K=G^\theta`$, $`A=B\cap\theta(B)`$, and $`M=A\cap K`$, where $`B`$ is the actual point-image subgroup of $`\mathbf B`$.

**Theorem goal.** The subgroups $`K`$, $`A`$, and $`B`$ admit the compatible embedded Lie-subgroup structures required by that definition. The group $`K`$ is maximal compact. The subgroup $`A`$ is the full real-point group of a split geometrically maximal torus. The image $`\mathfrak h`$ of the actual differential of $`A\hookrightarrow G`$ is a Cartan subalgebra of $`\mathfrak g_0=\mathrm{Lie}(G)`$, and its adjoint action is triangularizable over $`\mathbb R`$. If $`\mathfrak b`$ is the corresponding differential image for $`B`$, then

$$
\Delta^+=\lbrace\alpha\in\Delta:\mathfrak g_\alpha\subseteq\mathfrak b\rbrace
$$

is a positive system in the canonical Lie root system $`\Delta`$.

The unipotent radical of $`\mathbf B`$ exists, and its real-point image is the subgroup $`N`$ used in the notation definition. Comparison of Lie roots with algebraic torus characters must use these actual inclusions.

This statement has no completed Lean proof. Conditional definitions of these objects do not prove the assertions of this theorem.

For a smooth central double cover, its inverse image of $`K`$ has the
compatible compact Lie-group structure used by the module definitions.

**Proposition.** Let $`\mathbf G`$ be a smooth geometrically connected affine
group over $`\mathbb R`$ admitting a split geometrically maximal torus. Let
$`\mathbf B`$ be a real geometric Borel subgroup and let $`\vartheta`$ be an
algebraic involution of $`\mathbf G`$ whose composition with complex
conjugation defines a compact real form. Then $`\mathbf B`$ contains a
split geometrically maximal torus whose real points are stable under
$`\vartheta`$. See the [proof in the earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalExtension/OriginalCompatibleTorus.lean#L37).

**Lemma.** Let $`f\colon S\to G`$ and $`j\colon H\to G`$ be smooth
homomorphisms of finite-dimensional real Lie groups, with $`S`$ connected.
If the image of $`df_1`$ lies in that of $`dj_1`$, then
$`f(S)\subseteq j(H)`$. A group is perfect if it equals its commutator
subgroup. If $`S`$ is perfect and $`H`$ is solvable, then $`f`$ is trivial.

**Proof.** Naturality of the exponential and the differential inclusion
give $`f(\exp X)\in j(H)`$ for every $`X\in\mathrm{Lie}(S)`$. The
local exponential identifies a neighbourhood of zero with a neighbourhood
of the identity, so $`f^{-1}(j(H))`$ is an open subgroup of $`S`$. Each of its
cosets is open, and hence the subgroup is closed. Connectedness gives
$`f^{-1}(j(H))=S`$. A homomorphic image of a perfect group is perfect,
and a subgroup of a solvable group is solvable. The only perfect solvable
group is trivial. $`\square`$

**Corollary.** Let $`f\colon\mathrm{SL}_2(\mathbb R)\to G`$ be a
nontrivial smooth homomorphism and $`j\colon H\to G`$ a smooth
homomorphism from a solvable real Lie group. The image of $`dj_1`$ cannot
contain all three images under $`df_1`$ of the standard traceless matrices

$$
\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$

**Proof.** These matrices span $`\mathfrak{sl}_2(\mathbb R)`$. The group
$`\mathrm{SL}_2(\mathbb R)`$ is connected by its Iwasawa decomposition.
The elementary transvections generate this group. Conjugation by
$`\mathrm{diag}(2,1/2)`$ multiplies their parameters by $`4`$ in the
upper triangular subgroup and by $`1/4`$ in the lower triangular subgroup.
The commutators with this diagonal element therefore give every
transvection, which proves perfectness. The lemma applies.
$`\square`$

**Definition.** Let $`\mathfrak g`$ be a finite-dimensional real Lie
algebra with Cartan subalgebra $`\mathfrak a`$. For each map
$`\chi:\mathfrak a\to\mathbb R`$, write

$$
\mathfrak g_\chi=\lbrace x\in\mathfrak g:
\text{ for every }h\in\mathfrak a\text{ there exists }k\in\mathbb N
\text{ such that }(\mathrm{ad}h-\chi(h)\mathrm{id})^k x=0\rbrace.
$$

Put $`\Phi=\lbrace\chi:\mathfrak a\to\mathbb R: \chi\ne0,\space\mathfrak g_\chi\ne\lbrace0\rbrace\rbrace`$. For a Lie subalgebra
$`\mathfrak b`$ containing $`\mathfrak a`$, put

$$
R_{\mathfrak b}=\lbrace\chi\in\Phi:\mathfrak g_\chi\subseteq\mathfrak b\rbrace.
$$

**Lemma (Lie subalgebras containing the Cartan).** With this notation,
suppose that $`\mathrm{ad}h`$ is triangularizable over
$`\mathbb R`$ for every $`h\in\mathfrak a`$, and that
$`\dim_{\mathbb R}\mathfrak g_\chi=1`$ for every $`\chi\in\Phi`$.
Then every Lie subalgebra $`\mathfrak b`$ containing
$`\mathfrak a`$ satisfies

$$
\mathfrak b=\mathfrak a+
\sum_{\chi\in R_{\mathfrak b}}\mathfrak g_\chi.
$$

**Proof.** Since $`\mathfrak a\subseteq\mathfrak b`$, the space
$`\mathfrak b`$ is stable under the adjoint action of
$`\mathfrak a`$. The generalized weight decomposition gives

$$
\mathfrak b=\sum_\chi(\mathfrak b\cap\mathfrak g_\chi).
$$

The zero generalized weight space is $`\mathfrak a`$, so its
intersection with $`\mathfrak b`$ is $`\mathfrak a`$. If
$`\chi\ne0`$ and $`\mathfrak b\cap\mathfrak g_\chi\ne\lbrace0\rbrace`$,
choose a nonzero vector in the intersection. Every vector of the
one-dimensional space $`\mathfrak g_\chi`$ is a scalar multiple
of that vector. Thus $`\mathfrak g_\chi\subseteq\mathfrak b`$.
These are exactly the summands indexed by $`R_{\mathfrak b}`$.
This proves the asserted equality. $`\square`$

**Lemma (brackets at adjacent roots).** Let $`\mathfrak g`$ be a
finite-dimensional real Lie algebra whose solvable radical is contained
in its center. Let $`\mathfrak a`$ be a Cartan subalgebra such that
$`\mathrm{ad}h`$ is triangularizable over $`\mathbb R`$
for every $`h\in\mathfrak a`$. With the generalized root spaces
$`\mathfrak g_\alpha`$ and the set $`\Phi`$ defined above, let
$`\alpha,\beta,\gamma\in\Phi`$ satisfy $`\alpha+\beta=\gamma`$.
There exist $`x\in\mathfrak g_\alpha`$ and
$`y\in\mathfrak g_\beta`$ such that $`[x,y]\ne0`$.

**Proof.** Put $`\mathfrak d=[\mathfrak g,\mathfrak g]`$ and
$`\mathfrak a_{\mathfrak d}=\mathfrak a\cap\mathfrak d`$.
The
[[node:unitary_shimura.semisimple_root_normalization|center--derived decomposition]]
makes $`\mathfrak d`$ semisimple and gives
$`\mathfrak a=Z(\mathfrak g)\oplus\mathfrak a_{\mathfrak d}`$.
By the
[[node:root_data.derived_cartan|derived Cartan comparison]],
$`\mathfrak a_{\mathfrak d}`$ is a splitting Cartan in
$`\mathfrak d`$. Each original root vanishes on the center, and
restriction identifies the nonzero roots with those of
$`\mathfrak a_{\mathfrak d}`$. Denote the restricted roots by
$`\alpha_{\mathfrak d},\beta_{\mathfrak d},\gamma_{\mathfrak d}`$.
They satisfy
$`\alpha_{\mathfrak d}+\beta_{\mathfrak d}=\gamma_{\mathfrak d}`$.
Write $`\mathfrak d_\eta`$ for the root space of $`\eta`$
relative to $`\mathfrak a_{\mathfrak d}`$.

In $`\mathfrak d`$, let $`p`$ and $`q`$ be the nonnegative
integers giving the endpoints of the $`\alpha_{\mathfrak d}`$-string
through $`\beta_{\mathfrak d}`$, so that its highest root is
$`\beta_{\mathfrak d}+p\alpha_{\mathfrak d}`$ and its lowest
root is $`\beta_{\mathfrak d}-q\alpha_{\mathfrak d}`$.
Put $`\ell=p+q`$. Since
$`\beta_{\mathfrak d}+\alpha_{\mathfrak d}`$ is a root,
$`p\geq1`$. Choose the rank-one triple $`(h,e,f)`$ with
$`h=\alpha_{\mathfrak d}^{\vee}`$,
$`[h,e]=2e`$, $`[h,f]=-2f`$, and $`[e,f]=h`$, where
$`e\in\mathfrak d_{\alpha_{\mathfrak d}}`$ and
$`f\in\mathfrak d_{-\alpha_{\mathfrak d}}`$. Choose a nonzero
vector $`v`$ in the highest root space. The root-string formula
$`\beta_{\mathfrak d}(h)=q-p`$ gives
$`[h,v]=(q-p+2p)v=\ell v`$. Since the next higher root space
vanishes, $`[e,v]=0`$.

For $`j\in\mathbb N`$, put
$`v_j=(\mathrm{ad}f)^jv`$. The rank-one relations give,
by induction,

$$
[e,v_{j+1}]=(j+1)(\ell-j)v_j.
$$

These identities imply $`v_j\ne0`$ for $`0\leq j\leq\ell`$:
vanishing at the least positive such index would contradict
the preceding identity and $`v_0=v\ne0`$. Moreover,
$`v_p\in\mathfrak d_{\beta_{\mathfrak d}}`$, and

$$
[e,v_p]=p(\ell-p+1)v_{p-1}\ne0,
$$

since $`1\leq p\leq\ell`$.

Include these vectors into the original $`\mathfrak g`$.
The inclusion is injective and preserves brackets. Since the roots
vanish on $`Z(\mathfrak g)`$, the weight-space comparison for the
[[node:root_data.derived_cartan|original ideal inclusion]]
places the images of $`e`$ and $`v_p`$ in
$`\mathfrak g_\alpha`$ and $`\mathfrak g_\beta`$, respectively.
Their bracket remains nonzero. This proves the assertion. $`\square`$

**Corollary (closure under root addition).** Under the hypotheses of
the lemma, let $`\mathfrak b`$ contain $`\mathfrak a`$. If
$`\alpha,\beta\in R_{\mathfrak b}`$ and
$`\alpha+\beta\in\Phi`$, then
$`\alpha+\beta\in R_{\mathfrak b}`$.

**Proof.** Put $`\gamma=\alpha+\beta`$. The lemma gives
$`x\in\mathfrak g_\alpha`$ and $`y\in\mathfrak g_\beta`$
with $`[x,y]\ne0`$. Both vectors lie in $`\mathfrak b`$, so
$`[x,y]\in\mathfrak b\cap\mathfrak g_\gamma`$. Every nonzero
root space is one-dimensional, by comparison with the semisimple
derived Cartan. Hence this intersection equals
$`\mathfrak g_\gamma`$, proving the assertion. $`\square`$

**Corollary (exclusion of opposite root spaces).** Let $`G`$ and
$`B`$ be finite-dimensional real Lie groups, with the underlying
group of $`B`$ solvable. Let $`i:B\to G`$ be a smooth
homomorphism. Put $`\mathfrak g=\mathrm{Lie}(G)`$, let
$`\mathfrak a`$ be a Cartan subalgebra, and let
$`\chi:\mathfrak a\to\mathbb R`$ be a map. Suppose that a
nontrivial smooth homomorphism
$`f:\mathrm{SL}_2(\mathbb R)\to G`$ has differential
$`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g`$ satisfying

$$
\varphi(E)\in\mathfrak g_\chi,\qquad
\varphi(F)\in\mathfrak g_{-\chi},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$

The two root spaces $`\mathfrak g_\chi`$ and
$`\mathfrak g_{-\chi}`$ cannot both be contained in
$`\mathrm{im}(di_1)`$.

**Proof.** Suppose that both spaces are contained in this image.
Then $`\varphi(E)`$ and $`\varphi(F)`$ belong to the image.
The differential image is a Lie subalgebra, so it also contains

$$
[\varphi(E),\varphi(F)]
=\varphi([E,F])
=\varphi\negthinspace\left(\begin{pmatrix}1&0\\0&-1\end{pmatrix}\right).
$$

This contradicts the preceding rank-one exclusion theorem.
$`\square`$

**Lemma.** Let $`R`$ be a subset of a finite reduced crystallographic
root system $`\Phi`$. Suppose that $`R`$ contains no pair $`\alpha,-\alpha`$
and that $`\beta+\gamma\in R`$ whenever $`\beta,\gamma\in R`$ and
$`\beta+\gamma\in\Phi`$. For every $`\alpha\in R`$,

$$
\left\langle\sum_{\beta\in R}\beta,\alpha^\vee\right\rangle>0.
$$

**Proof.** Fix $`\alpha\in R`$. If $`\beta\in R`$ has negative pairing
with $`\alpha^\vee`$, put $`k=-\langle\beta,\alpha^\vee\rangle`$.
The roots $`\beta`$ and $`\alpha`$ are linearly independent, since
$`\Phi`$ is reduced and $`-\alpha\notin R`$. The root string contains
$`\beta+j\alpha`$ for all integers $`0\leq j\leq k`$. Closure under
addition implies that $`s_\alpha\beta=\beta+k\alpha`$ belongs to $`R`$.
Its pairing with $`\alpha^\vee`$ is the negative of that of $`\beta`$.
Reflection is injective, so these pairs cancel in the sum. Every
unpaired term has nonnegative pairing. The root $`\alpha`$ is unpaired,
since its reflection is $`-\alpha`$, and contributes two. $`\square`$

**Corollary (a regular Cartan element).** Let $`\mathfrak g`$ be a
finite-dimensional real Lie algebra whose solvable radical is contained
in its center. Let $`\mathfrak a`$ be a Cartan subalgebra such that
$`\mathrm{ad}h`$ is triangularizable over $`\mathbb R`$
for every $`h\in\mathfrak a`$, and let $`\Phi`$ be its nonzero
roots. Let $`R\subseteq\Phi`$ satisfy the following conditions:
if $`\alpha,\beta\in R`$ and $`\alpha+\beta\in\Phi`$, then
$`\alpha+\beta\in R`$; and no $`\alpha\in R`$ has
$`-\alpha\in R`$. There exists $`H\in\mathfrak a`$ such that

$$
\alpha(H)>0\quad(\alpha\in R),\qquad
\beta(H)\ne0\quad(\beta\in\Phi).
$$

The second condition means that $`H`$ is regular.

**Proof.** Put $`\mathfrak d=[\mathfrak g,\mathfrak g]`$ and
$`\mathfrak c=\mathfrak a\cap\mathfrak d`$. Restriction gives
a bijection from $`\Phi`$ to the roots of the split semisimple
Lie algebra $`\mathfrak d`$ relative to $`\mathfrak c`$.
This bijection preserves sums and opposite pairs. Indeed, all original
roots vanish on $`Z(\mathfrak g)`$, and
$`\mathfrak a=Z(\mathfrak g)\oplus\mathfrak c`$, so equality
after restriction implies equality on $`\mathfrak a`$. Denote
the image of $`R`$ by $`R_{\mathfrak d}`$, and put

$$
\sigma=\sum_{\alpha\in R_{\mathfrak d}}\alpha
\in\mathfrak c^*.
$$

The preceding lemma gives $`\sigma(\alpha^\vee)>0`$ for every
$`\alpha\in R_{\mathfrak d}`$.

Let $`B_{\mathfrak d}`$ be the Killing form of $`\mathfrak d`$,
and let $`H_0\in\mathfrak c`$ be its dual to $`\sigma`$, so
$`B_{\mathfrak d}(H_0,X)=\sigma(X)`$ for all
$`X\in\mathfrak c`$. The restriction of
$`B_{\mathfrak d}`$ to the split Cartan is positive definite:

$$
B_{\mathfrak d}(X,X)=\sum_{\beta}\beta(X)^2,
$$

where the sum ranges over its roots, which span $`\mathfrak c^*`$.
For each root $`\alpha`$, let $`T_\alpha\in\mathfrak c`$
be the Killing-form dual to $`\alpha`$. Then
$`\alpha(T_\alpha)=B_{\mathfrak d}(T_\alpha,T_\alpha)>0`$
and $`\alpha^\vee=2T_\alpha/\alpha(T_\alpha)`$. It follows that

$$
\alpha(H_0)=\frac{\alpha(T_\alpha)}2
\sigma(\alpha^\vee)>0
\qquad(\alpha\in R_{\mathfrak d}).
$$

Include $`H_0`$ into the original $`\mathfrak a`$. Its values on
the roots in $`R`$ remain strictly positive. This is the same
Killing-dual comparison as in the
[[node:unitary_shimura.imaginary_parameter_centralizer|Cartan parameter comparison]],
applied only to the actual derived ideal.

For regularity, choose $`V\in\mathfrak a`$ such that
$`\beta(V)\ne0`$ for every $`\beta\in\Phi`$. Such a vector
exists because finitely many proper linear hyperplanes cannot cover
a vector space over the infinite field $`\mathbb R`$. The strict
inequalities
$`\alpha(H_0)+t\alpha(V)>0`$, for $`\alpha\in R`$, hold
on an open neighbourhood of $`t=0`$. Each remaining equation
$`\beta(H_0)+t\beta(V)=0`$ excludes exactly one real parameter.
The complement of this finite set is dense in $`\mathbb R`$.
Choose $`t`$ in that open neighbourhood outside the finite set, and
put $`H=H_0+tV`$. Then $`H`$ has both asserted properties.
This completes the proof. $`\square`$

**Proposition (a solvable differential image).** Let $`G`$ and
$`B`$ be finite-dimensional real Lie groups, with the underlying
group of $`B`$ solvable. Suppose that
$`\mathfrak g=\mathrm{Lie}(G)`$ has central solvable radical.
Let $`\mathfrak a`$ be a Cartan subalgebra such that
$`\mathrm{ad}h`$ is triangularizable over $`\mathbb R`$
for every $`h\in\mathfrak a`$, and let $`\Phi`$ be its nonzero
roots. For each $`\alpha\in\Phi`$, suppose that a nontrivial
smooth homomorphism
$`f_\alpha:\mathrm{SL}_2(\mathbb R)\to G`$ has
differential $`\varphi_\alpha`$ satisfying

$$
\varphi_\alpha(E)\in\mathfrak g_\alpha,\qquad
\varphi_\alpha(F)\in\mathfrak g_{-\alpha},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$

Let $`i:B\to G`$ be a smooth homomorphism such that
$`\mathfrak a\subseteq\mathrm{im}(di_1)`$. There exists
a regular element $`H\in\mathfrak a`$ such that

$$
\mathrm{im}(di_1)\subseteq\mathfrak a+
\sum_{\substack{\alpha\in\Phi\\\alpha(H)>0}}
\mathfrak g_\alpha.
$$

**Proof.** Put $`\mathfrak b=\mathrm{im}(di_1)`$, which
is a Lie subalgebra containing $`\mathfrak a`$, and put
$`R=\lbrace\alpha\in\Phi:\mathfrak g_\alpha\subseteq\mathfrak b\rbrace`$.
The adjacent-root bracket theorem shows that $`R`$ is closed
under root addition. The exclusion of opposite root spaces applied
to each $`f_\alpha`$ shows that $`R`$ contains no opposite pair.
The preceding corollary therefore gives a regular
$`H\in\mathfrak a`$ with $`\alpha(H)>0`$ for every
$`\alpha\in R`$.

Every nonzero root space is one-dimensional, by the comparison with
the split semisimple derived ideal. The earlier decomposition of
Lie subalgebras containing the Cartan gives

$$
\mathfrak b=\mathfrak a+
\sum_{\alpha\in R}\mathfrak g_\alpha.
$$

Since every root in $`R`$ is positive on $`H`$, this equality
implies the asserted containment. $`\square`$

**Lemma (subgroup inclusion and complexification).** Let $`G`$ be
an affine real algebraic group, and let $`P,Q\subseteq G`$
be algebraic subgroups. If $`P\subseteq Q`$, then
$`P_{\mathbb C}\subseteq Q_{\mathbb C}`$ inside the actual
complexification $`G_{\mathbb C}`$. Conversely, suppose that
$`P`$ is smooth and geometrically connected and that $`Q`$
is closed in $`G`$. Then

$$
P_{\mathbb C}\subseteq Q_{\mathbb C}
\quad\Longrightarrow\quad P\subseteq Q.
$$

**Proof.** The first assertion follows by applying the original
base-change functor to the homomorphism expressing $`P\subseteq Q`$
and using the canonical identifications with the base-changed
subobjects. For the converse, let $`x\in P(\mathbb R)`$.
Its complexification belongs to $`Q_{\mathbb C}(\mathbb C)`$.
The closed-subgroup real-point descent criterion puts the original
$`x`$ in $`Q(\mathbb R)`$. Every regular equation of $`Q`$
therefore vanishes on $`P(\mathbb R)`$. Smoothness and geometric
connectedness imply that these real points determine the regular
functions of $`P`$. The original inclusion of $`P`$ consequently
factors through $`Q`$. $`\square`$

**Lemma (geometric Borel maximality over the real field).** Let
$`G`$ be an affine real algebraic group and let
$`B\subseteq G`$ be a closed
[[node:reductive_groups.geometric_borel_definition|geometric Borel subgroup]],
so that $`B_{\mathbb C}`$ is a Borel subgroup of
$`G_{\mathbb C}`$. Let $`P\subseteq G`$ be a smooth,
geometrically connected closed subgroup for which $`P(\mathbb C)`$
is solvable. If $`B\subseteq P`$, then $`B=P`$.
Moreover, the original real point group $`B(\mathbb R)`$ is
solvable whenever $`B`$ is affine.

**Proof.** The original complexification of $`P`$ is a smooth,
geometrically connected closed subgroup. The pullback adjunction and
the canonical isomorphism of the base-changed subobject identify its
complex point group with the original $`P(\mathbb C)`$.
Thus $`P_{\mathbb C}`$ is a connected solvable closed subgroup.
The inclusion $`B_{\mathbb C}\subseteq P_{\mathbb C}`$ and
Borel maximality give $`B_{\mathbb C}=P_{\mathbb C}`$.
The preceding lemma gives $`P\subseteq B`$, and hence $`B=P`$.

The point group $`B_{\mathbb C}(\mathbb C)`$ is solvable by
the geometric Borel hypothesis. The canonical complexification
identifies it with $`B(\mathbb C)`$, and the original map
$`B(\mathbb R)\to B(\mathbb C)`$ is injective. A subgroup of
a solvable group is solvable, proving the last assertion.
$`\square`$

**Theorem (the original Borel filtration and torus projection).**
Let $`G`$ be a smooth geometrically connected affine real
algebraic group. Suppose that
$`\mathfrak g=\mathrm{Lie}(G(\mathbb R))`$ has central
solvable radical. Let $`B\subseteq G`$ be a smooth,
geometrically connected closed geometric Borel subgroup, and let
$`j_A:A\hookrightarrow G`$ be a closed split torus contained in
$`B`$. Suppose that $`\mathrm{im}(dj_{A,1})`$ is a Cartan
subalgebra $`\mathfrak a`$ and that $`\mathrm{ad}h`$ is
triangularizable over $`\mathbb R`$ for every $`h\in\mathfrak a`$.
For each nonzero root $`\alpha`$, suppose that a nontrivial smooth
homomorphism $`f_\alpha:\mathrm{SL}_2(\mathbb R)\to G(\mathbb R)`$
has differential $`\varphi_\alpha`$ satisfying

$$
\varphi_\alpha(E)\in\mathfrak g_\alpha,\qquad
\varphi_\alpha(F)\in\mathfrak g_{-\alpha},\qquad
E=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
F=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
$$

Then there exist a regular $`H\in\mathfrak a`$, a closed
embedding $`\rho:G\hookrightarrow\mathrm{GL}_n`$, real
weights $`w_1,\ldots,w_n`$, integral weights
$`m_1,\ldots,m_n`$, a cocharacter $`c:\mathbb G_m\to A`$,
and algebraic homomorphisms $`s:A\to B`$ and $`p:B\to A`$
with the following properties:

$$
\begin{gathered}
m_i<m_j\quad\Longleftrightarrow\quad w_i<w_j,\\
\rho(\exp(tH))=\mathrm{diag}(e^{tw_1},\ldots,e^{tw_n})
\quad(t\in\mathbb R),\\
\rho(j_A(c(u)))=\mathrm{diag}(u^{m_1},\ldots,u^{m_n})
\quad(u\in\mathbb R^\times),\\
j_B\circ s=j_A,\qquad p\circ s=\mathrm{id}_A.
\end{gathered}
$$

Here $`j_B`$ is the original inclusion of $`B`$. For every
commutative real algebra $`R`$, the original group $`B(R)`$ is
given by

$$
B(R)=\lbrace g\in G(R):\rho(g)_{ij}=0
\text{ whenever }m_i<m_j\rbrace,
$$

and

$$
\rho(s(p(b)))_{ij}=
\begin{cases}
\rho(b)_{ij},&m_i=m_j,\\
0,&m_i\ne m_j
\end{cases}
\qquad(b\in B(R)).
$$

Finally, the original inclusion differential satisfies

$$
\mathrm{im}(dj_{B,1})=
\mathfrak a+\sum_{\substack{\alpha\ne0\\\alpha(H)>0}}\mathfrak g_\alpha.
$$

**Proof.** The preceding lemma proves solvability of
$`B(\mathbb R)`$. The differential chain rule for the original
inclusion $`A\hookrightarrow B\hookrightarrow G`$ gives
$`\mathfrak a\subseteq\mathrm{im}(dj_{B,1})`$.
Apply the solvable differential-image proposition to the prescribed
rank-one homomorphisms. It gives a regular $`H\in\mathfrak a`$
such that

$$
\mathrm{im}(dj_{B,1})\subseteq
\mathfrak a+\sum_{\alpha(H)>0}\mathfrak g_\alpha.
$$

The
[[node:unitary_shimura.cocharacter_conjugation|regular Cartan filtration theorem]]
gives an ordered cocharacter of the original torus and a smooth
geometrically connected closed filtration subgroup $`P`$, with
section and projection to the original $`A`$. Its specialization
is the prescribed block-diagonal map, and $`P(R)`$ is solvable
for every commutative real algebra $`R`$. The differential
formula for this same filtration gives

$$
\mathrm{im}(dj_{P,1})=
\mathfrak a+\sum_{\alpha(H)>0}\mathfrak g_\alpha.
$$

Consequently the differential image of the original $`B`$ lies
in that of $`P`$. Since $`B`$ is smooth and geometrically
connected and $`P`$ is closed, differential inclusion gives
$`B\subseteq P`$. Apply geometric Borel maximality to
$`P(\mathbb C)`$, which is solvable. It follows that $`B=P`$
as original real subgroup schemes. The section, projection,
matrix identities, and differential formula for $`P`$ therefore
give the asserted identities for the original $`B`$.
This completes the proof. $`\square`$

**Proposition (regularity of the original geometric Borel).** Let
$`\mathbf G`$ be a real algebraic group, let $`\mathbf B`$ be a
subgroup scheme, and suppose its actual complexification is a Borel
subgroup. Then the original structure morphism of $`\mathbf B`$
is smooth and geometrically connected.

**Proof.** The definition gives smoothness and geometric connectedness
on the actual base-changed subgroup. Transfer these properties through
the canonical isomorphism with the pullback of the original subgroup.
Smoothness descends along the faithfully flat quasi-compact morphism
$`\mathrm{Spec}\mathbb C\to\mathrm{Spec}\mathbb R`$.
To prove geometric connectedness, it suffices to test over algebraically
closed field extensions $`E/\mathbb R`$. There is an
$`\mathbb R`$-embedding $`\mathbb C\hookrightarrow E`$, since
$`\mathbb C/\mathbb R`$ is algebraic and $`E`$ is algebraically
closed. Base change of the complex subgroup to $`E`$ is connected.
The iterated pullback isomorphism identifies this scheme with the actual
base change of $`\mathbf B`$ from $`\mathbb R`$ to $`E`$.
Thus every such base change is connected, which proves geometric
connectedness of the original structure morphism. $`\square`$

**Proposition (closedness of the original geometric Borel).** Let
$`\mathbf G`$ be a real group scheme and let $`\mathbf B`$ be a
subgroup scheme whose actual complexification is a Borel subgroup of
$`\mathbf G_{\mathbb C}`$. Then the original inclusion
$`\mathbf B\hookrightarrow\mathbf G`$ is a closed immersion.

**Proof.** The complexified inclusion is a closed immersion. The projection
$`\mathbf G_{\mathbb C}\to\mathbf G`$ is finite, since
$`\mathbb C/\mathbb R`$ is finite. Their composition is therefore
universally closed. The projection
$`\mathbf B_{\mathbb C}\to\mathbf B`$ is surjective, so universal
closedness of that composition implies universal closedness of the
original inclusion. The preceding proposition gives smoothness of
$`\mathbf B`$ over $`\mathbb R`$, hence the inclusion is locally of
finite type. The inclusion is a monomorphism, and is therefore separated.
It is thus a proper monomorphism, hence a closed immersion.
$`\square`$
