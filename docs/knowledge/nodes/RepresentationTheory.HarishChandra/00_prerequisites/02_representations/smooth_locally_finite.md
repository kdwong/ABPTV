---
id: unitary_shimura.smooth_locally_finite
title: "Smooth locally finite representations and finite compact multiplicities"
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.Modules.AlgebraActionRestriction
    - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinite
    - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothRepresentationRestriction
  declarations:
    - Langlands.RealCoveringGroups.IsSmoothFiniteRepresentation
    - Langlands.RealCoveringGroups.IsLocallyFinite
    - Langlands.RealCoveringGroups.IsSmoothLocallyFinite
    - Langlands.RealCoveringGroups.IsAdmissible
    - Langlands.RealCoveringGroups.IsSmoothLocallyFinite.isLocallyFinite
    - Langlands.RealCoveringGroups.finiteOrbitDerivative
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_iff_contMDiff
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_of_representationEquiv
    - Langlands.RealCoveringGroups.smoothFiniteRepresentation_change_realScalars
    - Langlands.RealCoveringGroups.finiteOrbitDerivative_map
    - Langlands.RealCoveringGroups.IsSmoothFiniteRepresentation.comp
    - Langlands.RealCoveringGroups.IsSmoothLocallyFinite.comp
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 4.9, p. 711; Definition 5.5, p. 718; multiplicity spaces (10.4),
      pp. 727-728
  - artifact: mit-18-757-2023-lecture5
    locator: Definitions 5.1 and 5.7, pp. 28 and 30
generality:
  reviewed: true
  prompt: "Does smoothness impose an arbitrary topology on the entire representation space?"
  verdict: "No. Smoothness is imposed on finite-dimensional invariant subspaces with their canonical finite-dimensional topology. Compact multiplicities are measured against smooth irreducible finite-dimensional representations."
tags:
  - unitary-shimura
  - abptv
---

# Smooth locally finite representations and finite compact multiplicities

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Definition 4.9](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 711; [Definition 5.5](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 718; multiplicity spaces (10.4), pp. 727-728. These passages use compact types and their multiplicities. Smooth local finiteness and admissibility are standard background, specified separately in [MIT 18.757, Lecture 5, Definitions 5.1 and 5.7, pp. 28 and 30](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec05.pdf). Those reference numbers belong to the MIT notes.

Let $`K`$ be a finite-dimensional real Lie group and let $`V`$ be a complex vector
space with a representation $`\rho`$ of $`K`$.

**Definition.** The representation $`\rho`$ is **locally finite** if every
$`v\in V`$ belongs to a finite-dimensional $`K`$-invariant complex subspace.
The representation is **smooth and locally finite** if each vector belongs
to such a subspace $`W`$ and every orbit map $`k\mapsto\rho(k)w`$ from $`K`$ to $`W`$
is smooth for every $`w\in W`$.

Here $`W`$ carries its canonical finite-dimensional real manifold structure.
One may realize that structure using any norm compatible with its complex
vector-space structure. Changes of such norms are linear diffeomorphisms;
the definition is therefore independent of the auxiliary norm. No topology
on $`V`$ is part of this definition.

**Definition.** A representation is **admissible** if

$$
\dim_{\mathbb C}\mathrm{Hom}_K(\tau,V)<\infty
$$

for every smooth irreducible finite-dimensional complex representation
$`\tau`$ of $`K`$. The vector space of intertwiners is the ordinary space of
complex-linear maps commuting with the specified actions.
For a specified compact real form, restriction of a rational action
has this smooth local finiteness property. The regular coefficients
restrict to smooth functions on the compact group.

**Proposition.** Let $`K'`$ be a real Lie group and let
$`f:K'\to K`$ be a smooth homomorphism. If $`\rho`$ is smooth
and finite-dimensional, then $`\rho\circ f`$ is smooth. If
$`\rho`$ is smooth and locally finite, then $`\rho\circ f`$
is smooth and locally finite.

**Proof.** An orbit map for $`\rho\circ f`$ is the composition
of an orbit map for $`\rho`$ with $`f`$, so it is smooth. Every
finite-dimensional $`K`$-invariant subspace is also
$`K'`$-invariant. Apply the first assertion to each such subspace
in the definition of smooth local finiteness. $`\square`$
