---
id: unitary_shimura.spherical_fpp
title: The Fundamental Parallelepiped Bound for Spherical Unitarity
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.distinguished_unitarity_criterion
- unitary_shimura.normalized_rank_one_scalars
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalSphericalFPP
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ReducedFactors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CanonicalFPP
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalCartanCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.ReducedWordDomain
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalMultiplicityFPP
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.HarishChandraFPP
  declarations:
  - Langlands.RealCoveringGroups.SphericalFPP
  - Langlands.RealCoveringGroups.reducedWeylFactors
  - Langlands.RealCoveringGroups.canonical_cartan_fpp_obstruction
  - Langlands.RealCoveringGroups.exists_original_cartan_coordinates
  - Langlands.RealCoveringGroups.nonneg_coroot_argument_of_reduced_product
  - Langlands.RealCoveringGroups.sphericalFPP_of_multiplicity_forms
  - Langlands.RealCoveringGroups.sphericalFPP
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 13, equations (13.9), (13.12), and (13.15)(a), Theorem 13.10 and Lemma 13.13; application to Lemma 14.6, pp. 745-746
generality:
  reviewed: true
  prompt: Does the argument concern the original spherical representations in every split finite root type, with the original form and coroot normalizations?
  verdict: The theorem applies to the distinguished constituent of the prescribed split real principal series in every finite reduced crystallographic type. It retains central directions and allows singular dominant parameters. The Section 13 hypothesis supplies the original normalized intertwiners, the long form, its ordinary values, and reduced factorization. The Cartan restriction and the upper bound are proved.
tags:
- unitary-shimura
- abptv
---

# The Fundamental Parallelepiped Bound for Spherical Unitarity

Let $`G`$ be a split real reductive linear group in the setting of ABPTV.
Fix a minimal parabolic subgroup $`MAN`$, a maximal compact subgroup
$`K`$, and the associated split Cartan subalgebra $`\mathfrak a`$.
Let $`\mathfrak a_s`$ be its intersection with the derived Lie algebra and
put $`E=\mathfrak a_s^*`$. Choose $`Y\in\mathfrak a`$ with
$`\alpha(Y)\ne0`$ for every root $`\alpha`$. Let $`\Delta`$ be the simple
system for the positive roots $`\alpha(Y)>0`$. Write $`W`$ for the Weyl group and $`w_0`$
for its longest element. Let $`J_G(\lambda)`$ denote the distinguished
irreducible spherical constituent of the original normalized principal series.

**Definition.** The fundamental parallelepiped in the dominant chamber is

$$
\mathcal F=\lbrace\nu\in E:0\leq\langle\nu,\alpha^\vee\rangle\leq1
\text{ for every }\alpha\in\Delta\rbrace.
$$

The predicate `SphericalFPP` asserts that the semisimple restriction of
every real dominant unitary original spherical parameter lies in
$`\mathcal F`$. The original parameter space and its central directions
are retained. For a word $`s_{i_1}\cdots s_{i_k}`$, the ordered roots
used in its factors are
$`\beta_j=s_{i_k}\cdots s_{i_{j+1}}\alpha_{i_j}`$.
The function `reducedWeylFactors` records the pairs $`(i_j,\beta_j)`$.
These roots are positive when the word is reduced.

**Admitted prerequisites.** The original long-form criterion of [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) and the factorization (13.12) are the admitted Section 13 inputs.
For the compact multiplicities the criterion supplies the Hermitian long form
at an opposing parameter with zero central part. On the complexified derived
Cartan the normalized rank-one integral has compact weights $`0,\pm2`$.
The corresponding scalars are $`1`$ and $`(1-z)/(1+z)`$ by [[result:13.13]].
Their common action at a wall follows by taking the ordinary value.

**Theorem.** For every real dominant original spherical parameter
$`\lambda`$, unitarity of $`J_G(\lambda)`$ implies

$$
\langle\lambda,\alpha^\vee\rangle\leq1
\qquad\text{for every }\alpha\in\Delta.
$$

The assertion holds for every finite reduced crystallographic type,
including exceptional types and unequal root lengths.

**Proof.** Put $`\nu=\lambda|_{\mathfrak a_s}`$. The Killing form embeds
$`E_{\mathbb C}`$ into the original compact multiplicity space
$`\mathrm{Hom}_M(\mathfrak g_{s,\mathbb C},\mathbb C)`$.
Indeed, $`M`$ centralizes the Cartan, and invariance and nondegeneracy
of the Killing form give equivariance and injectivity. For a normalized
root triple, put $`D=\tfrac12\mathrm{ad}(X_\alpha-X_{-\alpha})`$.
On the Cartan,

$$
D^2H=-\tfrac12\alpha(H)\alpha^\vee,
\qquad D^3H=-DH.
$$

The resulting cyclic subspace has compact weights $`0,\pm2`$.
Evaluation at the identity identifies the original spherical
multiplicity with $`\mathrm{Hom}_M(\mathfrak g_{s,\mathbb C},\mathbb C)`$.
Under this identification, the original rank-one integral acts by the
Section 13 scalars on the three compact weight spaces. The zero-weight
space in the Cartan is the reflection hyperplane. The coroot line lies
in the sum of the two nonzero weight spaces, whose scalars agree. Thus
the Cartan restriction is

$$
R_\alpha(z)=\frac{I+zs_\alpha}{1+z}.
$$

The Killing identification intertwines root and coroot reflections,
including unequal root lengths. Orthonormal coordinates for the pullback
of the original multiplicity inner product preserve positivity of its
restricted form. These comparisons are proved in the cited declarations.

Suppose that $`J_G(\lambda)`$ is unitary and that
$`S=\lbrace\alpha\in\Delta:\langle\nu,\alpha^\vee\rangle>1\rbrace`$
is nonempty. [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) gives $`w_0\nu=-\nu`$ and a nonnegative
initial long form. Let
$`\eta=\sum_{\alpha\in S}\varpi_\alpha`$, where the fundamental
weights satisfy
$`\langle\varpi_\alpha,\beta^\vee\rangle=\delta_{\alpha\beta}`$.
Opposition preserves $`S`$, so $`\eta\ne0`$ and $`w_0\eta=-\eta`$.
Every $`\nu_t=\nu+t\eta`$, $`t\geq0`$, is dominant and opposing.

Let $`w_L`$ be the longest element of the Levi with simple roots
$`\Delta\setminus S`$, and write $`w_0=u w_L`$ length additively.
For every positive coroot outside this Levi, positivity and integrality
of its simple-coroot coefficients give

$$
\langle\nu,\beta^\vee\rangle>1,
\qquad \langle\eta,\beta^\vee\rangle\geq1.
$$

Extend each $`\nu_t`$ by zero on the split center. All Cartan
restrictions of the simple intertwiners depend only on the derived
parameter. The restriction of the long form at the original parameter
$`\lambda`$ therefore agrees with the restriction at the zero-central
extension of $`\nu_0`$. The normalized factorization gives
$`A(t)=B(t)C`$ on the Cartan, where $`C`$ is the fixed Levi matrix.
To evaluate the factorization at an ordinary parameter, one may approach
it along a strictly dominant real direction. Every limiting factor has
argument $`z\geq0`$, so its denominator $`1+z`$ is nonzero and the
meromorphic value equals the ordinary product. The outside-Levi factors in
$`B(t)`$ are invertible: their eigenvalues are $`1`$ and
$`(1-z)/(1+z)`$, with $`z>1`$. Thus $`A(t)`$ has constant rank.
Every factor argument is nonnegative, as proved by the reduced-word
comparison. Formula (13.9) makes this continuous family Hermitian.

Every Levi factor fixes $`\eta`$, and each factor in $`B(t)`$ tends
to its reflection. Consequently

$$
A(t)\eta\longrightarrow u\eta=-\eta.
$$

The positive and negative indices of a continuous Hermitian family of
constant rank are locally constant. Hence the nonnegativity of $`A(0)`$
would imply $`A(t)\geq0`$ for all $`t\geq0`$. This contradicts
$`\langle\eta,A(t)\eta\rangle\longrightarrow-\Vert\eta\Vert^2<0`$.
The proof includes singular long forms at reducibility parameters.
Only the Cartan restriction is asserted to have constant rank; the full
adjoint representation is not required to be petite. $`\square`$

## Applications

The application to complex orthogonal parameters is
[[node:unitary_shimura.orthogonal_spherical_bound|Lemma 14.6]].
The formal proof of [[lean:Langlands.RealCoveringGroups.sphericalFPP]]
uses [[lean:Langlands.RealCoveringGroups.section13_spherical_standard_intertwiners]]
for the Section 13 assumptions stated above.
[Verification of the general theorem and Lemma 14.6](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/reviews/spherical-fpp-lemma-14-6-verification-2026-11-23.json)

The earlier Lean edition contains supporting arguments in [`OriginalCartanRankOne.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/OriginalCartanRankOne.lean#L25) and [`SplitLinearFPP.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/SplitLinearFPP.lean#L46).
