---
id: unitary_shimura.opposite_chambers
title: The two extreme chambers and the relative longest element
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_chambers
- unitary_shimura.relative_long_element
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OppositeChambers
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_initial
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_opposite
  - Langlands.RealCoveringGroups.StandardIntegral.long_admissible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The two extreme chambers and the relative longest element

Let $`\xi`$ be positive for the standard Levi $`J`$. Under the
bijection of chambers and admissible Weyl elements the empty
chamber corresponds to the identity. The full chamber corresponds
to $`w_Gw_J`$ for the longest elements of the full Weyl group
and the stabilizer of $`\xi`$.

**Proof.** The identity inverts no root. The relative longest
element inverts exactly the positive roots pairing strictly
positively with $`\xi`$. A shortest Weyl element carrying $`-\xi`$
to the dominant chamber has exactly these inversions as well.
Thus the two coincide, and the latter carries $`J`$ to simple
roots. All relative walls therefore occur in its sign set.
$`\square`$
