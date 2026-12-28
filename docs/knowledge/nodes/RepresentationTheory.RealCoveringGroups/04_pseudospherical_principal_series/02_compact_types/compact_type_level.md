---
id: unitary_shimura.compact_type_level
title: Spectral level of compact types
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.compact_representation_differential
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 4.9(2), p. 711
generality:
  reviewed: true
  prompt: Are the actual maps and the stated assumptions retained without asserting unproved geometric comparisons?
  verdict: The statement is restricted to its explicit conditional scope; existence, integration and period assertions are not inferred.
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactTypeLevel
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
  declarations:
  - Langlands.RealCoveringGroups.HasRepresentationLevelAtMost
  - Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential_comp_eq_of_curves
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_comp_of_restricted_rotations
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
  - Langlands.RealCoveringGroups.rotationSpectralNormBound_of_conjugate_time_sign
  - Langlands.RealCoveringGroups.HasRepresentationLevelAtMost.mono
  - Langlands.RealCoveringGroups.HasRepresentationLevelAtMost.of_injective_intertwining
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_equiv
  - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_sign
  - Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost
  - Langlands.RealCoveringGroups.hasCompactTypeLevelAtMost_mk
  - Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost.mono
  - Langlands.RealCoveringGroups.hasCompactTypeLevelAtMost_iff_of_sign
---

# Spectral level of compact types

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 4.9(2)](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 711. This is the paper's spectral-level definition, stated first for a specified family of compact tangent vectors and then applied to the normalized root generators. The passage to isomorphism classes is auxiliary.

Let $`K`$ be a compact real Lie group, let $`\mathcal T(K)`$ be the existing set of isomorphism classes of smooth irreducible finite-dimensional complex representations, and let $`(Z_\alpha)_{\alpha\in I}`$ be a specified family in its actual tangent Lie algebra.

**Definition.** A representative $`\mu`$ has **level at most $`c`$ relative to this family** if $`c\geq0`$ and every $`\gamma\in\mathbb C`$ that is an eigenvalue of the actual operator $`d\mu(iZ_\alpha)`$ satisfies $`\lvert\gamma\rvert\leq c`$, for every $`\alpha\in I`$.

**Proposition.** This condition is invariant under isomorphism and therefore defines a predicate on $`\mathcal T(K)`$. It is monotone in $`c`$ and is inherited by any smooth subrepresentation. It is unchanged when any of the vectors $`Z_\alpha`$ is independently replaced by its negative.

**Proof.** The actual differential intertwines under the same equivalence, so transporting a nonzero eigenvector preserves its eigenvalue. An injective intertwiner sends each nonzero eigenvector of the subrepresentation to a nonzero eigenvector in the ambient representation. Negating a root vector negates its imaginary differential and all its eigenvalues, preserving their absolute values. Monotonicity follows from transitivity of the real order. $`\square`$

**Proposition.** Let $`j\colon K'\to K`$ be a smooth homomorphism of
real Lie groups and let $`\mu`$ be a smooth finite-dimensional complex
representation of $`K`$. Suppose each prescribed rotation $`\gamma'`$ in
$`K'`$ satisfies $`j\circ\gamma'=\gamma`$ for a prescribed rotation $`\gamma`$
in $`K`$. If $`\mu`$ has level at most $`c`$ for the ambient family, then
$`\mu\circ j`$ has level at most $`c`$ for the subgroup family.

**Proof.** The orbit curves of $`\mu\circ j`$ along $`\gamma'`$ and of
$`\mu`$ along $`\gamma`$ coincide. Their imaginary differentials and
hence their eigenvalues agree. Apply the ambient bound for each
retained rotation. $`\square`$

By monotonicity the bound $`1/2`$ implies the bound $`1`$, which implies
the bound $`2`$. These three bounds apply to the normalized
root-rotation family in the pseudospherical-type definition.


The restriction comparison also permits reversal of the parameter
in any matched rotation. The imaginary differential changes sign
under reversal. An eigenvalue of the reversed differential is the
negative of an eigenvalue of the original differential, and these
eigenvalues have the same norm.

**Proposition.** Let $`\gamma`$ and $`\eta`$ be smooth curves through
the identity of the compact group. Suppose $`\eta(t)=g\gamma(ut)g^{-1}`$
for a fixed group element $`g`$ and $`u\in\lbrace1,-1\rbrace`$. Then every
spectral norm bound for the imaginary differential of $`\gamma`$
also holds for that of $`\eta`$.

**Proof.** The action of $`g^{-1}`$ intertwines the actions of $`\eta(t)`$
and $`\gamma(ut)`$ for every $`t`$. Differentiation intertwines their
imaginary differentials, and the intertwiner is invertible.
For $`u=-1`$, reversal negates the eigenvalue and preserves its
absolute value. $`\square`$
