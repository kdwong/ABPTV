---
id: unitary_shimura.restricted_iwasawa_construction
title: Construction of the determinant data from the Iwasawa expansion
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_radicals
- unitary_shimura.determinant_basis
- unitary_shimura.ambient_multiplicities
- unitary_shimura.radial_dimension
- unitary_shimura.restricted_iwasawa
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaConstruction
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.restricted_iwasawa
---

# Construction of the determinant data from the Iwasawa expansion

**Theorem.** Fix a chamber and split coordinates with $`A(y)=-H(y)`$ on the real split Cartan. Suppose given homogeneous generators of the two minimal radicals, the zero-weight generators, and the coordinate forms satisfying duality on the opposite and zero-weight generators. Assume the linear Iwasawa expansion and the reality of its compact coordinates on the compact conjugates of the split Cartan. Then these choices extend to restricted Iwasawa coordinates including a projection with invariant kernel and the complete Weyl-invariant system of determinant multiplicities.

**Proof.** Choose the functional with value one on every simple root. The expansion implies the spanning assertion for the two minimal radicals and the centralizer. Apply the determinant basis proposition, obtaining the scalars $`c_i`$. Take $`D=\lbrace1\rbrace\cup\lbrace c_i\mid i\rbrace`$. The function $`m_D`$ is invariant by the ambient Weyl representatives and positive on the simple roots. Its values on all positive roots give the correct contributions by the dimension formula. All the coordinate identities follow. $`\square`$
