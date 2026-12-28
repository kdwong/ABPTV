---
id: unitary_shimura.levi_representative
title: A compact Levi representative for each stabilizer element
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_chamber
- unitary_shimura.split_transport
- unitary_shimura.split_coroot_dual
- unitary_shimura.opposite_chambers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviRepresentative
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.levi_representative
---

# A compact Levi representative for each stabilizer element

**Lemma.** Let $`\xi`$ be dominant with zero simple set $`J`$ and let
the compact Levi be the centralizer of the parabolic grading.
For every $`w`$ fixing $`\xi`$ there is a compact Levi element $`k`$
such that

$$
  \mathrm{Ad}(k)H_y=H_{y\circ w}
$$

for every real split direction $`y`$.

**Proof.** Take a reduced expression for $`w`$ using the simple
reflections indexed by $`J`$. Each of the chosen representatives
of these reflections in the compact group fixes the grading by
the reflection formula. Consequently the representative belongs
to the compact Levi. Compose the representatives in the reverse
order, since the action on split directions is by precomposition.
The formula follows by induction on the length. $`\square`$
