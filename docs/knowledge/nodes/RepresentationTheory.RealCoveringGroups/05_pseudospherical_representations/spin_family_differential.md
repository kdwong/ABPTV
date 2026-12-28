---
id: unitary_shimura.spin_family_differential
title: Differential of the split Spin family isomorphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- classical_and_exceptional_groups.spin_vector_action
- classical_and_exceptional_groups.spin_normalizer_comparison
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinFamilyDifferential
  declarations:
  - Langlands.RealCoveringGroups.exists_orthogonalLieEquiv_of_continuous_spin_iso
  - Langlands.RealCoveringGroups.nonempty_typeBLieEquiv_of_continuous_spin_iso
verification:
  alignment: pending
---

# Differential of the split Spin family isomorphism

**Proposition.** Let $`G`$ be a finite-dimensional real Lie group and let
$`G\simeq\mathrm{Spin}(Q)`$ be a topological group
isomorphism, where $`Q(x)=\sum_i s_i x_i^2`$ and $`s_i\in\lbrace1,-1\rbrace`$ on at least
two coordinates. The differential of the Clifford vector action identifies
$`\mathrm{Lie}(G)`$ with the Lie algebra of matrices skew-adjoint for
$`S=\mathrm{diag}(s_i)`$. It intertwines the exponential maps through the
vector action. For signature $`(r+1,r)`$, with $`r\geq1`$, the resulting Lie
algebra is isomorphic to the standard split orthogonal matrix Lie algebra.

**Proof.** The continuous vector representation is smooth. Polarization of
the preserved quadratic form gives $`A^{\mathsf T}SA=S`$ for every matrix $`A`$
in its image. Differentiation gives $`X^{\mathsf T}S=-SX`$ for every $`X`$ in the
image of the differential. The Clifford plane subgroups transport to smooth
one-parameter subgroups of $`G`$. Their derivatives span the skew-adjoint
matrices, so the differential is surjective. For a vector in the kernel,
naturality places its exponential line in the two-element kernel of
the vector action. The exponential line is connected and begins at the
identity, so it is constant. Differentiating at zero proves injectivity.
The exponential identity
follows from naturality. In signature $`(r+1,r)`$, a change to a basis with
$`r`$ hyperbolic pairs and one positive vector gives the standard split
orthogonal form. $`\square`$
