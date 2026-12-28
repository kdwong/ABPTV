---
id: unitary_shimura.restricted_iwasawa_gradings
title: The complete restricted coordinates from two interior gradings
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.graded_minimal_radical
- unitary_shimura.minimal_radicals_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaGradings
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.restricted_iwasawa_of_gradings
---

# The complete restricted coordinates from two interior gradings

**Theorem.** Let $`C,F`$ be opposite minimal refinements of a reductive
algebra with split embeddings $`-A,A`$. For each refinement suppose that
its minimal radical is positively graded by one interior direction
for its split embedding. The two directions may differ. Assume the
weights in the split coordinates are fundamental, and assume the
real involution fixes the compact directions and the real compact
conjugates of the split directions. Then there is a real compact
basis for which the complete restricted Iwasawa coordinates exist,
with the two radical spans equal to the specified minimal radicals.

**Proof.** Apply the proposition on the restricted weights separately
to $`C`$ and $`F`$. The change of sign between the split embeddings gives
negative and positive families for $`A`$, respectively. The construction
from the two minimal sums supplies a compact basis and the restricted
coordinates. The opposite radical may acquire a different generating
set, with its span unchanged. $`\square`$
