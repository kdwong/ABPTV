---
id: unitary_shimura.complementary_series_of_constituents
title: Complementary Series of Distinguished Constituents
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.invariant_hermitian_forms
- unitary_shimura.distinguished_factor
- unitary_shimura.associated_linear_group
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.ComplementarySeries
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplementarySeries
  declarations:
  - Langlands.RealCoveringGroups.complementarySeries
  - Langlands.RealCoveringGroups.UnitaryShimuraCorrespondence
  - Langlands.RealCoveringGroups.unitaryShimuraCorrespondence_iff_bijOn
verification:
  definition: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 7 and Conjecture 7.1, pp. 722–723
---

# Complementary Series of Distinguished Constituents

Fix two families of distinguished constituents $`J(\nu)`$ and
$`J^\sharp(\eta)`$, indexed by complex-valued real-linear functionals on
$`\mathfrak a`$ and $`\mathfrak a^\sharp`$, respectively. Fix a real-linear
isomorphism $`D:\mathfrak a^\sharp\to\mathfrak a`$ and write
$`D^t\nu=\nu\circ D`$.

**Definition.** The complementary series of $`J`$ is the set of parameters
$`\nu`$ for which the compact action and the real Lie algebra action on
$`J(\nu)`$ admit an invariant positive definite Hermitian form. Define the
complementary series of $`J^\sharp`$ by the same condition. The assertion
of the unitary Shimura correspondence for the two families is

$$
\forall\nu,\qquad J(\nu)\text{ is unitarizable}
\quad\Longleftrightarrow\quad J^\sharp(D^t\nu)\text{ is unitarizable}.
$$

**Proposition.** This assertion holds if and only if $`D^t`$ restricts to a
bijection between the two complementary series sets.

**Proof.** The transpose is invertible, with inverse given by precomposition
with $`D^{-1}`$. The pointwise equivalence of membership therefore implies
that the restriction is injective and surjective. Conversely, if a target
parameter $`D^t\nu`$ belongs to the target set, surjectivity supplies a source
parameter in the source set mapping to it. Injectivity of the ambient
transpose identifies that parameter with $`\nu`$. $`\square`$

The actions of both families are supplied. Their construction from normalized
principal series and the identification $`D=d\Psi`$ on the original Cartan
Lie algebras are separate prerequisites for Conjecture 7.1.
