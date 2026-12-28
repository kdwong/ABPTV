---
id: unitary_shimura.differentiated_finite_representation
title: The differentiated finite-dimensional representation
kind: definition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_representation_differential
  - unitary_shimura.finite_representation_lie_differential
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.DifferentiatedFiniteRepresentation
  declarations:
    - Langlands.RealCoveringGroups.finiteRepresentationLieHom
    - Langlands.RealCoveringGroups.complexifiedFiniteRepresentationLieHom
    - Langlands.RealCoveringGroups.complexifiedFiniteRepresentationLieHom_apply
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The differentiated finite-dimensional representation

Let \(K\) be a finite-dimensional real Lie group and let \(\rho\) be a
smooth representation on a finite-dimensional complex vector space
\(V\). Put \(\mathfrak k=\operatorname{Lie}(K)\). The bracket on
\(\operatorname{End}_{\mathbb C}(V)\) is the commutator.

**Definition.** The differentiated representation is the real Lie
algebra homomorphism
\[
d\rho:\mathfrak k\longrightarrow\operatorname{End}_{\mathbb C}(V)
\]
whose underlying linear map is the
[[node:unitary_shimura.compact_representation_differential|actual orbit differential]]:
\[
(d\rho(X))v=d(k\mapsto\rho(k)v)_1(X).
\]
Its complexification is the complex Lie algebra homomorphism
\[
d\rho_{\mathbb C}:\mathbb C\otimes_{\mathbb R}\mathfrak k
\longrightarrow\operatorname{End}_{\mathbb C}(V),
\qquad d\rho_{\mathbb C}(z\otimes X)=z\,d\rho(X).
\]
These maps are Lie algebra homomorphisms by the
[[node:unitary_shimura.finite_representation_lie_differential|bracket identities]]
for the original differential and its complex-linear extension.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DifferentiatedFiniteRepresentation.lean#L72) includes supplementary proofs for this entry.
