---
id: unitary_shimura.weyl_signs
title: The relation between sign chambers and Weyl elements
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.relative_chambers
- unitary_shimura.relative_walls
- unitary_shimura.weyl_levi_chamber
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylSigns
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.RelativeChamber
  - Langlands.RealCoveringGroups.StandardIntegral.IsWeylChamber
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_signs
  - Langlands.RealCoveringGroups.StandardIntegral.chamber_unique
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The relation between sign chambers and Weyl elements

Let $`\xi`$ be positive for $`J`$. A relative chamber is a set
of normalized forms negative at some point of $`X_J`$ off the
walls. It corresponds to $`w`$ when $`wJ\subset\Delta`$ and it
contains the form of each root with strictly positive
$`\xi`$-pairing exactly when that root belongs to the inversion
set of $`w`$. Each $`w`$ taking $`J`$ to simple roots has exactly
one such chamber.

**Proof.** Use the point in $`X_J`$ furnished by the Weyl chamber
point lemma. All relevant roots are positive by dominance of
$`\xi`$. The sign of each form is the sign of the corresponding
coroot pairing, so the point is regular and its chamber has the
required signs. Each form is obtained from such a root, which
also proves uniqueness. $`\square`$
