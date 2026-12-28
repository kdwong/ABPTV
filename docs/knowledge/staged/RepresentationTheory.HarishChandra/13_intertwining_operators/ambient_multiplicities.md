---
id: unitary_shimura.ambient_multiplicities
title: Weyl invariance and positivity of the restricted multiplicities
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.ambient_representatives
- unitary_shimura.radial_multiplicity
- unitary_shimura.cartan_chamber
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientMultiplicities
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.restricted_dimension
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.radial_multiplicities
---

# Weyl invariance and positivity of the restricted multiplicities

**Proposition.** Suppose the split Cartan map is $`A(y)=-H(y)`$ on real split directions. The numbers $`\dim_{\mathbb C}\mathfrak g^-(v)`$ are constant on restricted Weyl orbits. For any finite set $`D\subset\mathbb R_{>0}`$ containing $`1`$, the function $`m_D`$ is Weyl invariant and is strictly positive at every simple root.

**Proof.** Choose $`k`$ realizing precomposition by $`w`$. For $`Z\in\mathfrak g^-(v)`$,

$$
[A(y),\mathrm{Ad}(k^{-1})Z]=
\mathrm{Ad}(k^{-1})[A(y\circ w),Z]
=-y(wv)\mathrm{Ad}(k^{-1})Z.
$$

This gives an injection into $`\mathfrak g^-(wv)`$. Applying the same argument to $`w^{-1}`$ gives equality of dimensions. The assertion for the sum follows by linearity of $`w`$.

For each simple restricted root $`\alpha`$, a complex root $`\lambda`$ restricts to $`\alpha`$ by the Cartan hypothesis. A nonzero vector in its root space remains nonzero under the embedding of the derived algebra and belongs to $`\mathfrak g^-(\alpha)`$. Thus the term at $`d=1`$ is positive. Every other term is nonnegative. $`\square`$
