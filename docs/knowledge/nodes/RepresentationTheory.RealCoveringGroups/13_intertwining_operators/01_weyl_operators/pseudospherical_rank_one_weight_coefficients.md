---
id: unitary_shimura.pseudospherical_rank_one_weight_coefficients
title: The normalized scalar recurrences for rank-one compact weights
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneEvenSineKernels
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactConvolutionFiniteVectors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactRankOneIntegral
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRotationDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactRankOneIntegral
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneKernelDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootParameterCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootRotationSubspace
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanRootKernelRotation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalSimpleRootLieIntertwining
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGenuineSimpleRootReflection
  declarations:
  - Langlands.RealCoveringGroups.evenSineKernel_centeredWeight_integral
  - Langlands.RealCoveringGroups.exists_smooth_kFinite_compact_weightedConvolution
  - Langlands.RealCoveringGroups.exists_smooth_kFinite_compact_weightedConvolution_of_intervalIntegrable
  - Langlands.RealCoveringGroups.exists_reflected_compact_evenSineKernel_intertwiner
  - Langlands.RealCoveringGroups.exists_nonzero_evenSineKernel_scalar_on_rotation_weights
  - Langlands.RealCoveringGroups.exists_pseudospherical_rotation_weight_decomposition
  - Langlands.RealCoveringGroups.exists_reflected_compact_evenSineKernel_intertwiner_nonzero_on_pseudospherical_type
  - Langlands.RealCoveringGroups.covering_rootRotation_lieAdjoint_cartan_and_upper
  - Langlands.RealCoveringGroups.exists_borel_rank_one_decomposition
  - Langlands.RealCoveringGroups.linearCharacter_eq_zero_of_ambient_positive_root_sum
  - Langlands.RealCoveringGroups.projected_simple_rootRotation_preserves_other_positive_root_sum
  - Langlands.RealCoveringGroups.projected_rootRotation_fixes_cartan_root_kernel
  - Langlands.RealCoveringGroups.surjective_tangent_sum_of_smooth_product_factors
  - Langlands.RealCoveringGroups.exists_pseudospherical_principalSeries_compact_kernel
  - Langlands.RealCoveringGroups.covering_borel_differential_range_and_logarithm
  - Langlands.RealCoveringGroups.exists_covering_pseudospherical_simple_root_integral_intertwiner
  - Langlands.RealCoveringGroups.original_pseudospherical_rankOne_rotation_data
  - Langlands.RealCoveringGroups.exists_original_genuine_odd_simple_root_intertwiner
verification:
  alignment: pending
---

# The normalized scalar recurrences for rank-one compact weights

**Proposition.** Let $`\kappa\in(-1,1)`$ and $`z\in\mathbb C`$ with
$`\mathrm{Re}z\geq0`$. Put $`w_j=\kappa+2j`$ for $`j\in\mathbb Z`$.
The normalized scalars $`c_j`$ defined by $`c_0=1`$ and

$$
c_{\pm n}=
\prod_{i=0}^{n-1}
\frac{1\pm\kappa+2i-z}{1\pm\kappa+2i+z}
\qquad(n\geq0)
$$

satisfy the rank-one intertwining equations

$$
\begin{aligned}
c_{j+1}(z+1+w_j)&=c_j(-z+1+w_j),\\
c_{j-1}(z+1-w_j)&=c_j(-z+1-w_j).
\end{aligned}
$$

They are the unique solution of the outward recurrences obtained by
applying the first equation for $`j\geq0`$ and the second for $`j\leq0`$.

**Proof.** Each denominator has positive real part. Multiplication
by the last denominator gives the outward recurrence on each half
of the lattice. Those two recurrences and $`c_0=1`$ give uniqueness
by induction. At a negative weight the first equation is the second
equation at the next weight, since $`w_{j+1}=w_j+2`$. The same identity
gives the second equation at a positive weight. $`\square`$

For $`n\geq0`$ and $`|\kappa|<1`$, the centered integral

$$
\int_0^\pi \sin(t)^{2n}\exp\bigl(i\kappa(t-\pi/2)\bigr)\thinspace dt
$$

is positive and real. Its imaginary part vanishes by $`t\mapsto\pi-t`$,
and its real part is the integral of a nonnegative function that is
positive at $`\pi/2`$. The same substitution gives equality for
$`\kappa`$ and $`-\kappa`$. Thus the quarter-rotation-normalized integral
acts by a common nonzero scalar on these two weight spaces.

For a rotation $`r`$ and a compact extension $`\mu`$ of the inducing type,
the operator on compact inducing functions is

$$
(Tf)(k)=\mu\bigl(r(-\pi/2)\bigr)
          \int_0^\pi \sin(t)^{2n} f(r(t)k)\thinspace dt.
$$

It commutes with right translations. The signed conjugation identity
for $`m\in M`$ gives the inducing covariance. In the sign-reversing case,
the substitution $`t\mapsto\pi-t`$ contributes the endpoint $`r(-\pi)`$,
which is exactly the factor absorbed by the quarter-rotation
identification. On each finite-dimensional orbit space the integral is
a linear map, so it preserves smoothness and compact finiteness.
The same convolution construction applies to an interval-integrable
scalar kernel. Its product with a continuous orbit coefficient is
integrable on the closed interval, so the linear evaluation on each
finite-dimensional orbit is defined.

For the rotations of the original double cover, the element $`r(2\pi)`$
is either the identity or the nontrivial covering element. The
pseudospherical bound on the rotation weights and genuineness
then give either weight $`0`$ alone or weights in $`\lbrace-1/2,1/2\rbrace`$,
respectively. Hence the compact integral acts by a nonzero scalar
on the original pseudospherical compact type. The Cartan and
upper-root integral identities also hold for functions with values
in the inducing representation space, by applying each coordinate
functional and using the scalar identities.

For a simple positive root, the Borel tangent space is the sum of the
coroot line, the selected root space, the kernel of the root in the
Cartan, and the sum of the other positive root spaces. The logarithm
differential vanishes on the positive root spaces. The projected
rotation fixes the Cartan root kernel and preserves the sum of the
other positive root spaces. The tangent sum of the Borel and compact
inclusions is surjective whenever smooth product factors exist.

At a positive odd simple-coroot parameter, the quarter-rotation-normalized
integral between the principal series at that parameter and its reflection
intertwines their Lie algebra actions. Evaluation at the identity gives
the Cartan and upper-root sine-kernel identities on the rank-one summand,
equality of inducing scalars on the fixed Cartan directions, and zero on
the other positive root spaces. The compact equivariance and the
surjectivity of the tangent sum give the full intertwining identity.

For every $`n\in\mathbb N`$, set $`s=2n+1`$ in the [intertwining identity for real parameters](../../../../../../lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RealCoveringRankOneLieIntertwining.lean#L30).
Then $`s>0`$ and $`(\sin t)^{s-1}=(\sin t)^{2n}`$ on $`0<t<\pi`$.
Thus the Cartan and root identities and the intertwining relation for even powers follow from the same calculation.

The earlier Lean edition contains supporting arguments in [`PseudosphericalRankOneCoefficients.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalRankOneCoefficients.lean).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalCompactRankOneIntegral.lean#L138) includes supplementary proofs for this entry.
