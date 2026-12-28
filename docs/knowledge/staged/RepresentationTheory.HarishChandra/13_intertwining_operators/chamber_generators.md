---
id: unitary_shimura.chamber_generators
title: Choice of generators in the Levi nilradical
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_chamber
- harish_chandra.iwasawa_grading
- harish_chandra.minimal_pairings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberGenerators
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.levi_generators
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.levi_span
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.generators_span
---

# Choice of generators in the Levi nilradical

**Lemma.** In a Cartan chamber let $`N`$ be the chosen spanning
set of the minimal Levi nilradical and let $`S`$ be the homogeneous
generators of its Iwasawa decomposition. Every member of $`S`$ is
a weight vector for the Levi grading with positive integral
weight. In both the inducing algebra and the ambient algebra,
$`N`$ can be replaced by $`S`$ without changing the corresponding
nilradical spans.

**Proof.** The defining brackets of the Levi Iwasawa decomposition
give the weight assertion. The spans of $`S`$ and $`N`$ both equal
the image of the Levi minimal nilradical. Apply the Levi
embedding to this equality and add the span of the parabolic
nilradical. $`\square`$
