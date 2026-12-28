---
id: unitary_shimura.orthogonal_negative_factor_level
title: Rotation levels under projection to the negative orthogonal factor
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_type_level
- unitary_shimura.orthogonal_rank_one_rotations
- unitary_shimura.type_a_compact_plane_rotation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalNegativeFactorLevel
  declarations:
  - Langlands.RealCoveringGroups.orthogonalPairedPlaneGenerator
  - Langlands.RealCoveringGroups.orthogonalDoubledPlaneGenerator
  - Langlands.RealCoveringGroups.IsStandardOrthogonalGeneratorFamily
  - Langlands.RealCoveringGroups.isStandardOrthogonalGeneratorFamily_of_curves
  - Langlands.RealCoveringGroups.orthogonalPairedPlaneRotation_negativeFactorDifferential
  - Langlands.RealCoveringGroups.orthogonalDoubledPlaneRotation_negativeFactorDifferential
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_orthogonalProduct_comp_snd
verification:
  alignment: pending
---

# Rotation levels under projection to the negative orthogonal factor

Let $`P,Q`$ be finite coordinate sets with the standard Euclidean forms,
and let $`p_2\colon \mathrm{SO}(P)\times\mathrm{SO}(Q)\to \mathrm{SO}(Q)`$ be projection onto the negative factor.
A paired rotation rotates coordinate planes in the two factors through
angles $`t`$ and $`dt`$, respectively, with $`d\in\lbrace1,-1\rbrace`$.
A doubled rotation rotates a coordinate plane of the positive factor
through angle $`2t`$ and fixes the negative factor.

**Proposition.** Let $`\rho`$ be a smooth finite-dimensional complex
representation of $`\mathrm{SO}(Q)`$ and let $`c\geq0`$.
If $`\rho`$ has level at most $`c`$ on the coordinate-plane rotations,
then $`\rho\circ p_2`$ has level at most $`c`$ for every family of
tangents of paired or doubled rotations, each taken with either sign.
Conversely, a spectral bound of $`c`$ for $`\rho\circ p_2`$ on one
paired rotation implies the bound of $`c`$ for every coordinate-plane
rotation of $`\mathrm{SO}(Q)`$.

**Proof.** On a paired rotation the imaginary differential of
$`\rho\circ p_2`$ is $`d`$ times the imaginary differential of $`\rho`$
on the negative coordinate-plane rotation. The negative projection
of a doubled rotation is constant, so its imaginary differential
vanishes. Changing the overall tangent sign negates the eigenvalues
and preserves their moduli. This proves the forward implication and
gives the bound on one negative coordinate plane in the converse.
Any two coordinate-plane rotations in $`\mathrm{SO}(Q)`$ are
conjugate up to reversal of the parameter, so that bound holds on
every coordinate plane. $`\square`$

**Corollary.** If each curve in a prescribed family equals a paired
or doubled rotation with either orientation of its parameter, then
its tangent is the corresponding standard generator with either sign.

**Proof.** With the original orientation the tangents agree.
Reversal of the parameter differentiates to multiplication by $`-1`$
on the source tangent space. The chain rule gives the other sign.
$`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OrthogonalNegativeFactorLevel.lean#L207) includes supplementary proofs for this entry.
