---
id: unitary_shimura.linear_rank_one_integration
title: Integration of rank-one Lie homomorphisms into a linear Lie group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_lie_integration
- unitary_shimura.sl2_compact_generator_period
- unitary_shimura.semisimple_root_normalization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Integration paragraph following equation (4.3), p. 710
generality:
  reviewed: true
  prompt: Are the integration and period constructed on the original real SL2 and target group, with every additional hypothesis explicit?
  verdict: The actual differential of the given faithful smooth representation and the proved two-pi endomorphism identity force the constructed universal integration to kill its two-pi rotation. The original covering descent yields a unique smooth map on Ma's original real SL2 with the full actual differential. No integrating map, spectral condition, or period is assumed. The normalized-root corollary constructs both maps under the explicit derived-Cartan hypotheses. Faithful smooth representation data and those derived-Cartan hypotheses are not deduced here from the original algebraic group.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.RepresentationExponential
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.RepresentationCurveDifferential
  declarations:
  - Langlands.RealCoveringGroups.hasDerivAt_oneParameter_algebra
  - Langlands.RealCoveringGroups.oneParameter_algebra_eq_exp
  - Langlands.RealCoveringGroups.contMDiff_sl2UniversalRotation
  - Langlands.RealCoveringGroups.sl2UniversalTangentLieEquiv_rotation_generator
  - Langlands.RealCoveringGroups.mfderiv_universalRankOneRotation
  - Langlands.RealCoveringGroups.complexContinuousEndLieEquiv
  - Langlands.RealCoveringGroups.smoothRepresentationLieHom
  - Langlands.RealCoveringGroups.hasDerivAt_smoothRepresentation_rotation
  - Langlands.RealCoveringGroups.hasDerivAt_smoothRepresentation_curve
  - Langlands.RealCoveringGroups.smoothRepresentation_universalRotation_eq_exp
  - Langlands.RealCoveringGroups.universalRankOneHom_two_pi_eq_one_of_faithful
  - Langlands.RealCoveringGroups.existsUnique_rankOneHom_of_faithful
---

# Integration of rank-one Lie homomorphisms into a linear Lie group

**Differential lemma.** Let $`G`$ be a finite-dimensional real Lie group,
let $`V`$ be a finite-dimensional complex vector space, and let
$`R:G\to\mathrm{GL}_{\mathbb C}(V)`$ be a smooth representation. For
every smooth curve $`c:\mathbb R\to G`$ with $`c(0)=1`$,

$$
\left.\frac{d}{dt}\right|_{t=0}R(c(t))=dR_1(c'(0)),
$$

where the left side is differentiated in
$`\mathrm{End}_{\mathbb C}(V)`$, and the target tangent of $`dR_1`$
is identified with the same endomorphism algebra by the original units
chart. The assertion follows from the chain rule and that actual tangent
identification. No one-parameter subgroup law is required.

**Source in ABPTV.** The integration paragraph following (4.3), p. 710,
of [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3) uses the
integration of the normalized homomorphism into the original linear
group. This theorem supplies that standard Lie-theoretic step for a
given faithful smooth finite-dimensional representation. It does not
claim to be a separately numbered result of ABPTV.

Let $`G`$ be a finite-dimensional Hausdorff real Lie group with a
boundaryless model. Let $`V`$ be a finite-dimensional complex normed
space, and let

$$
R:G\longrightarrow\mathrm{GL}_{\mathbb C}(V)
$$

be a smooth injective group homomorphism. Here the general linear
group is the actual unit group of the complex continuous endomorphism
algebra, with its usual real Lie-group structure. Write
$`T:\mathrm{Lie}(\mathrm{SL}_2(\mathbb R))\to \mathfrak{sl}_2(\mathbb R)`$ for the already proved tangent isomorphism.
Put

$$
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$



**Theorem.** For every real Lie algebra homomorphism
$`\varphi:\mathfrak{sl}_2(\mathbb R)\to\mathrm{Lie}(G)`$,
there exists a unique smooth group homomorphism

$$
\Phi:\mathrm{SL}_2(\mathbb R)\longrightarrow G
\qquad\text{such that}\qquad d\Phi_1=\varphi\circ T.
$$

**Proof.** Let $`q:U\to\mathrm{SL}_2(\mathbb R)`$ be the existing universal
covering homomorphism, and construct its unique smooth integration
$`F:U\to G`$ with $`dF_1=\varphi\circ T\circ dq_1`$.
Write $`r(t)`$ for the identity-based lift of the matrix rotation


$$
\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}
$$

to $`U`$.
The actual differential of $`R`$, identified with the complex
endomorphism algebra by the usual units chart, preserves the Lie
bracket. Its composite $`\rho=dR_1\circ\varphi`$ is therefore a
finite-dimensional complex representation of the real matrix Lie
algebra. The actual representation of the lifted rotation satisfies

$$
R(F(r(t)))=\exp(t\rho(J)),
$$

by uniqueness of the smooth one-parameter subgroup with its prescribed
differential. The proved two-pi endomorphism identity gives
$`R(F(r(2\pi)))=1`$. Injectivity of $`R`$ gives $`F(r(2\pi))=1`$.
The descent theorem constructs the required smooth $`\Phi`$ and its
full differential. Uniqueness follows by composition with $`q`$ and
uniqueness on $`U`$. $`\square`$

**Corollary (normalized root integration).** Retain the hypotheses on
$`G`$, $`V`$, and $`R`$. Put $`\mathfrak g=\mathrm{Lie}(G)`$ and
$`\mathfrak d=[\mathfrak g,\mathfrak g]`$. Suppose that the solvable
radical of $`\mathfrak g`$ is central. Let $`\mathfrak b`$ be a
splitting Cartan subalgebra of $`\mathfrak d`$. Let $`\theta`$ be a smooth
automorphism of $`G`$ with smooth inverse such that its differential
restricts to a Cartan involution of $`\mathfrak d`$ and acts as $`-1`$ on
$`\mathfrak b`$. Here a Cartan involution means an involutive Lie
automorphism $`\tau`$ for which $`-B(X,\tau Y)`$ is positive definite,
where $`B`$ is the Killing form of $`\mathfrak d`$.
For every root $`\alpha`$ of $`\mathfrak b`$ in $`\mathfrak d`$, there is a
nonzero Lie algebra homomorphism $`\varphi:\mathfrak{sl}_2(\mathbb R) \to\mathfrak g`$ taking the standard diagonal generator to the
canonical Lie-algebra coroot, taking the standard upper triangular
generator into the $`\alpha`$-root space, and intertwining negative
transpose with $`d\theta_1`$. This homomorphism has a unique smooth
integration $`\Phi:\mathrm{SL}_2(\mathbb R)\to G`$ with the
full differential identity in the theorem.

**Proof.** The existing derived-Cartan normalization theorem constructs
$`\varphi`$ with the stated properties in the actual ambient tangent
Lie algebra. Apply the preceding theorem to $`\varphi`$. $`\square`$

All steps of this theorem and its normalized-root corollary are checked
in Lean. Neither the group-level exponential comparison nor the two-pi
identity in the target group is an assumption. Constructing the faithful
smooth representation of the original algebraic group, deducing the
derived-Cartan hypotheses, and the algebraic coroot comparison remain
separate obligations of the full root-rotation theorem.

The earlier Lean edition contains supporting arguments in [`ReductiveRootIntegration.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ReductiveRootIntegration.lean#L109).
