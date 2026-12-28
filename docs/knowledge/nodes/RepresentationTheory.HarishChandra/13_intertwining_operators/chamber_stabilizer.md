---
id: unitary_shimura.chamber_stabilizer
title: The grading line from the compact centralizer
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_chamber
- unitary_shimura.split_cartan
- harish_chandra.grading_stabilizer
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberStabilizer
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.grading_properties
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The grading line from the compact centralizer

**Lemma.** Let $`a`$ be the grading element of a Cartan chamber with
Levi inclusion $`e`$, and suppose the opposite split coordinates
satisfy $`A(x)=-e(a)`$. Suppose the compact centralizer of $`e(a)`$
lies in the compact Levi subgroup. Then $`\kappa(e(a),-)`$ vanishes
on $`\mathfrak k`$ and its compact stabilizer is contained in the
compact Levi subgroup. The symmetric decomposition required for
the grading line exists.

**Proof.** The split coordinates put $`e(a)`$ in $`\mathfrak p`$.
Orthogonality and the bracket condition follow from the Cartan
decomposition. The refined complex Cartan realizes $`e(a)`$ in
the image of the semisimple summand. The stabilizer lemma therefore
identifies the stabilizer of the functional with the centralizer of
the grading. $`\square`$
