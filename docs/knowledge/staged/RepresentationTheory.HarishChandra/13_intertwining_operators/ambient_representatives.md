---
id: unitary_shimura.ambient_representatives
title: Realization of the restricted Weyl action in the ambient pair
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.cartan_chamber
- unitary_shimura.split_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.AmbientRepresentatives
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.representative
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.representative
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.representative
---

# Realization of the restricted Weyl action in the ambient pair

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Lemma.** Let $`H`$ be the complexified split Cartan map of a Cartan presentation, with representatives of the simple reflections. For each $`w`$ in its restricted Weyl group there is $`k\in K`$ such that

$$
\mathrm{Ad}(k)H(y)=H(y\circ w)
$$

for every complexified split direction $`y`$.

**Proof.** The assertion for a simple reflection is the representative property of the corresponding minimal wall Levi. Precomposition is a right action, so the representative for a word is the product in reverse order of the representatives of its letters. Every element admits such a word. $`\square`$
