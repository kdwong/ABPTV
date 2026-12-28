---
id: unitary_shimura.regular_centralizer
title: The centralizer of a regular split direction
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_root_data
- unitary_shimura.cartan_presentation
- unitary_shimura.regular_to_interior
- unitary_shimura.ambient_representatives
- unitary_shimura.chamber_coordinates
- unitary_shimura.vanishing_restrictions
- harish_chandra.root_centralizers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RegularCentralizer
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.interior_centralizer
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.interior_centralizer
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.interior_centralizer
  - Langlands.RealCoveringGroups.StandardIntegral.CartanRootData.regular_centralizer
  - Langlands.RealCoveringGroups.StandardIntegral.CartanPresentation.regular_centralizer
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.regular_centralizer
---

# The centralizer of a regular split direction

For the assertions concerning a Cartan presentation it suffices to retain
only the [[node:unitary_shimura.cartan_root_data|compatible Cartan and restricted root data]].

**Theorem.** Let $`H(x)`$ be the image of the split direction $`x`$
in the ambient algebra of a Cartan presentation. Suppose $`x`$ is
regular, in the sense that $`x(\alpha)\ne0`$ for every restricted
root. Then every vector commuting with $`H(x)`$ commutes with all
$`H(y)`$.

**Proof.** First suppose that $`x`$ is interior. The restrictions of
the chosen simple absolute roots are nonnegative on the open
chamber. Apply the vanishing lemma on the face indexed by the empty
subset. Each absolute root vanishing at $`H(x)`$ then vanishes on every
$`H(y)`$. The root centralizer lemma proves the result in the
semisimple ideal. The decomposition into an element of that ideal
and an element centralizing it gives the result in the ambient
algebra. For arbitrary regular $`x`$, move it to the open chamber by a
Weyl element and use a representative acting on the split Cartan.
Conjugating back proves the assertion. $`\square`$
