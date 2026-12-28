---
id: unitary_shimura.rank_one_coroot_comparison
title: Diagonal comparison with an original algebraic cocharacter
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- tori.cocharacter_differential
- tori.cocharacter_neg_one_exponential
- unitary_shimura.sl2_tangent_matrix
- unitary_shimura.sl2_half_rotation_diagonal
- unitary_shimura.one_parameter_subgroups
- unitary_shimura.affine_rank_one_integration
- unitary_shimura.linear_rank_one_integration
- affine_group_schemes.real_points_linear_representation
- affine_group_schemes.closed_normal_subgroups
- unitary_shimura.notation
- unitary_shimura.root_rotation_fixed_subgroup
- unitary_shimura.normalized_root_rotations
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootEndpoint
  declarations:
  - Langlands.RealCoveringGroups.map_neg_one_eq_cocharacter_of_differential
  - Langlands.RealCoveringGroups.map_diag2_eq_cocharacter_of_differential
  - Langlands.RealCoveringGroups.map_neg_one_mem_compactCartanIntersection_of_cocharacter_differential
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.pi_mem_preimage_compactCartanIntersection
  - Langlands.RealCoveringGroups.IsNormalizedRootRotation.project_pi_eq_cocharacter_neg_one
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: The endpoint membership in (4.6), the diagonal coroot comparison immediately preceding (4.7), and its value at minus one, p. 711
generality:
  reviewed: true
  prompt: Does the comparison retain the original algebraic group and cocharacter, construct the faithful representation internally, and cover every nonzero real parameter without assuming algebraicity of the smooth rank-one map?
  verdict: The actual cocharacter differential identity remains explicit. Smoothness and the faithful algebraic representation are constructed, and the comparison includes every nonzero real parameter. When the cocharacter factors through the original torus subgroup scheme, whose real points are the stated B intersect theta(B), Cartan intertwining proves membership of the base endpoint in the original M and of the covering endpoint in its original preimage. The normalized-curve endpoint corollary retains the original subgroup atlas and smooth projection. Identification of the original algebraic coroot and proof of its differential identity remain obligations of the full root-rotation theorem.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Diagonal comparison with an original algebraic cocharacter

**Source in ABPTV.** The display immediately preceding (4.7), and its evaluation at minus one, p. 711, compare the integrated rank-one diagonal with the algebraic coroot. The theorem below supplies this comparison once the original cocharacter and its actual differential have been identified. It is not a separately numbered theorem of ABPTV.

Let $`\mathbf G`$ be a real affine algebraic group. Equip its original real-point group $`G=\mathbf G(\mathbb R)`$ with its existing regular-function topology and a prescribed compatible finite-dimensional real Lie group structure without boundary. Write $`\mathfrak g=\mathrm{Lie}(G)`$, and put

$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
$$

Let $`\lambda:\mathbb G_{m,\mathbb R}\to\mathbf G`$ be an actual algebraic cocharacter, and let $`\lambda_{\mathbb R}:\mathbb R^\times\to G`$ be its original real-point map. Identify $`T_1\mathbb R^\times`$ with $`\mathbb R`$. Let

$$
\varphi:\mathfrak{sl}_2(\mathbb R)\longrightarrow\mathfrak g
$$

be a real Lie algebra homomorphism, and let

$$
\Phi:\mathrm{SL}_2(\mathbb R)\longrightarrow G
$$

be a smooth homomorphism with actual differential $`d\Phi_1=\varphi`$, using the original matrix-inclusion tangent identification on the source.

**Theorem.** If

$$
d(\lambda_{\mathbb R})_1(1)=\varphi(H),
$$

then, for every $`x\in\mathbb R^\times`$,

$$
\Phi\begin{pmatrix}x&0\\0&x^{-1}\end{pmatrix}
=\lambda_{\mathbb R}(x).
$$

In particular, $`\Phi(-I)=\lambda_{\mathbb R}(-1)`$.

**Proof.** The actual cocharacter map is smooth by [[node:tori.cocharacter_differential|the real-point smoothness theorem]]. The two curves

$$
t\longmapsto\Phi\begin{pmatrix}e^t&0\\0&e^{-t}\end{pmatrix},
\qquad
t\longmapsto\lambda_{\mathbb R}(e^t)
$$

are smooth one-parameter subgroups with the same tangent vector at zero. The [[node:unitary_shimura.sl2_tangent_matrix|actual diagonal tangent calculation]] and the derivative of the real-unit exponential identify those tangent vectors with $`\varphi(H)`$ and $`d(\lambda_{\mathbb R})_1(1)`$, respectively. Uniqueness of smooth one-parameter subgroups proves the asserted equality for every positive real parameter.

Choose a faithful algebraic representation of the original group, and let $`R`$ be its standard complex linear action. The [[node:unitary_shimura.sl2_half_rotation_diagonal|half-rotation theorem]] gives

$$
R(\Phi(-I))=\exp\bigl(i\pi\thinspace dR_1(\varphi(H))\bigr).
$$

Apply [[node:tori.cocharacter_neg_one_exponential|the algebraic cocharacter formula at minus one]] to the composition of this actual algebraic representation with $`\lambda`$. The chain rule and the stated differential identity give

$$
R(\lambda_{\mathbb R}(-1))
=\exp\bigl(i\pi\thinspace dR_1(d(\lambda_{\mathbb R})_1(1))\bigr)
=\exp\bigl(i\pi\thinspace dR_1(\varphi(H))\bigr).
$$

Faithfulness implies $`\Phi(-I)=\lambda_{\mathbb R}(-1)`$.
For $`x<0`$, write $`x=(-1)(-x)`$, with $`-x>0`$, and use the actual group laws of both homomorphisms. This proves the assertion for every nonzero real parameter. $`\square`$

The theorem does not assume algebraicity of $`\Phi`$. Its differential hypothesis must still be established for the original algebraic coroot before it can complete the full ABPTV root-rotation theorem.

**Corollary (membership in the original compact intersection).** Let
$`\mathbf A\subseteq\mathbf G`$ be an algebraic subgroup with real-point
subgroup $`A=B\cap\theta(B)`$, where $`B\subseteq G`$ is a subgroup and
$`\theta`$ is a smooth automorphism with smooth inverse. Set
$`K=G^\theta`$ and $`M=A\cap K`$. Suppose that $`\lambda`$ is the
composite of an algebraic cocharacter into $`\mathbf A`$ with its original
inclusion into $`\mathbf G`$. Retain the differential hypotheses of the
theorem and suppose, in addition, that

$$
\varphi(-X^{\mathsf T})=d\theta_1(\varphi(X))
\qquad(X\in\mathfrak{sl}_2(\mathbb R)).
$$

Then $`\Phi(-I)=\lambda_{\mathbb R}(-1)\in M`$.

Let $`q:\widetilde S\to\mathrm{SL}_2(\mathbb R)`$ be a central double
covering homomorphism, let $`p:\widetilde G\to G`$ be the original central double
cover, and let $`F:\widetilde S\to\widetilde G`$ satisfy
$`pF=\Phi q`$. Put

$$
r(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.
$$

If $`\widetilde r`$ is its lift through $`q`$ with
$`\widetilde r(0)=1`$, then

$$
F(\widetilde r(\pi))\in p^{-1}(M).
$$

Furthermore, every normalized compact curve $`c:\mathbb R\to p^{-1}(K)`$
for $`\varphi`$, with the original subgroup Lie structure and smooth
projection, satisfies $`p(c(\pi))=\lambda_{\mathbb R}(-1)`$ and hence
$`c(\pi)\in p^{-1}(M)`$.

**Proof.** The cocharacter value at minus one factors through the original
inclusion of $`\mathbf A`$, so it belongs to its actual real-point
subgroup. The theorem identifies that value with $`\Phi(-I)`$.
The [[node:unitary_shimura.root_rotation_fixed_subgroup|Cartan-fixed rotation theorem]]
places $`\Phi(r(\pi))=\Phi(-I)`$ in $`K`$. Hence the element belongs
to $`A\cap K=M`$. The commuting covering diagram gives
$`p(F(\widetilde r(\pi)))=\Phi(-I)`$, proving the covering assertion.
For a normalized compact curve, the proved differential comparison gives
$`p(c(\pi))=\Phi(-I)`$; the same membership conclusion follows.
$`\square`$

The corollary derives endpoint membership from actual subgroup
factorization, Cartan intertwining and the cocharacter differential
identity. The equality of the original algebraic torus point subgroup
with $`B\cap\theta(B)`$ remains an explicit geometric hypothesis.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AffineCorootEndpoint.lean#L107) includes supplementary proofs for this entry.
