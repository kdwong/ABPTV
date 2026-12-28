---
id: unitary_shimura.orthogonal_spherical_bound
title: The Orthogonal Spherical Bound of Lemma 14.6
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.spherical_fpp
- unitary_shimura.imaginary_levi_cartan
- unitary_shimura.type_b_original_cartan
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OddOrthogonalGroup
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.TypeBCoroots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalTypeBCoroots
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Lemma146Original
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RealCoordinateNormalization
  declarations:
  - Langlands.RealCoveringGroups.splitOddOrthogonalForm
  - Langlands.RealCoveringGroups.splitOddOrthogonalGroup
  - Langlands.RealCoveringGroups.splitOddOrthogonalGroup_opposite_signature
  - Langlands.RealCoveringGroups.exists_typeB_simple_coroot_pairings
  - Langlands.RealCoveringGroups.exists_original_typeB_simple_coroot_pairings
  - Langlands.RealCoveringGroups.lemma146_original_orthogonal
  - Langlands.RealCoveringGroups.h146
  - Langlands.RealCoveringGroups.fact0a_of_lemma146
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 14.6, pp. 745-746; Section 8, (8.3)(a)-(b), pp. 725-726
generality:
  reviewed: true
  prompt: Are complex parameters, the full orthogonal group, its actual coroot normalization, and the weak endpoint retained?
  verdict: The conclusion concerns the distinguished spherical constituent of the full orthogonal group. The Section 8 reduction supplies a unitary constituent of the specified semisimple real factor with the inherited real coordinates. The proved general spherical theorem applies to this factor in its paired Cartan. The proof includes arbitrary nonreal coordinates, rank one, and the weak endpoint.
tags:
- unitary-shimura
- abptv
---

# The Orthogonal Spherical Bound of ABPTV 14.6

**Definition.** Let $`V=\mathbb R^{n+1}\oplus\mathbb R^n`$ and put

$$
B((x,y),(x',y'))=x\cdot x'-y\cdot y'.
$$

The group $`O(n+1,n)`$ is the full isometry subgroup of this bilinear
form in $`\mathrm{GL}(V)`$. These are the objects denoted by
`splitOddOrthogonalForm` and `splitOddOrthogonalGroup`. Negating $`B`$
does not change its isometry subgroup, so the opposite signature convention
$`O(n,n+1)`$ gives the same assertion. All components are retained.

Let $`J_G(\nu)`$ be the distinguished spherical constituent of the
original normalized principal series of $`G=O(n+1,n)`$.

**Admitted prerequisites.** The reduction (8.3)(a)--(b) passes unitarity
to the Levi centralizing the imaginary parameter and to its real semisimple
factors. The original Section 13 form and intertwining results are retained
exactly as in [[node:unitary_shimura.spherical_fpp|the general FPP theorem]]. The reduction
contains no coordinate inequality or FPP assertion.

**Lemma (ABPTV, [Lemma 14.6](https://doi.org/10.1090/S0894-0347-06-00530-3)).** Let $`\nu\in\mathbb C^n`$. Suppose
that exactly the first $`r\geq1`$ coordinates are real and that
$`\nu_1\geq\cdots\geq\nu_r\geq0`$. If

$$
\nu_r>\tfrac12
\quad\text{or}\quad
\nu_i-\nu_{i+1}>1\text{ for some }1\leq i<r,
$$

then $`J_G(\nu)`$ is not unitarizable.

**Proof.** Apply (8.3)(a)–(b) to a unitarizable spherical constituent.
The orthogonal factor on the zero coordinates of $`\mathrm{Im}\nu`$
has type $`B_r`$ and inherits the real parameter $`x=(\nu_1,\ldots,\nu_r)`$.
In the paired Cartan the simple coroots evaluate on $`x`$ as
$`x_i-x_{i+1}`$ for $`i<r`$ and $`2x_r`$ for the final short root.
Thus $`x`$ is dominant. Applying the
[[node:unitary_shimura.spherical_fpp|spherical fundamental-parallelepiped theorem]]
gives $`x_i-x_{i+1}\leq1`$ for every $`i<r`$ and $`x_r\leq\tfrac12`$,
contradicting the hypothesis. $`\square`$

**Corollary.** Under the same ordering, unitarity implies
$`\nu_1\leq r-\tfrac12\leq n-\tfrac12`$.

**Proof.** Sum the adjacent inequalities and use $`\nu_r\leq1/2`$:

$$
\nu_1=\nu_r+\sum_{i=1}^{r-1}(\nu_i-\nu_{i+1})
\leq\tfrac12+(r-1)=r-\tfrac12.
$$

The necessary inequality permits equality. Signed Weyl invariance
therefore gives $`\lvert\nu_i\rvert\leq n-\tfrac12`$ for every real
coordinate $`\nu_i`$, which is Fact 0(a). When there are no real
coordinates the assertion is vacuous. $`\square`$

The formal statement uses `SphericalPrincipalSeriesUnitarizable` for the
distinguished constituent of the full orthogonal group. Its Section 8
hypothesis identifies the real factor with its inherited Cartan coordinates.
Given the identification of the factor's Lie algebra with the split
orthogonal Lie algebra, the paired coordinates and their root identification are constructed in
[[lean:Langlands.RealCoveringGroups.exists_typeBPairedLieEquiv_matching_originalCartan]].
The signed-coordinate consequence is
[[lean:Langlands.RealCoveringGroups.fact0a_of_lemma146]].
The metaplectic bound is [[result:14.8]].

The earlier Lean edition contains supporting arguments in [`ImaginaryTypeB.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/ImaginaryTypeB.lean#L26).
