---
id: unitary_shimura.chamber_radicals
title: The two minimal radicals in the inducing Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_radicals
- harish_chandra.levi_radical_span
- unitary_shimura.cartan_chamber
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ChamberRadicals
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.levi_span_opposites
---

# The two minimal radicals in the inducing Levi

**Lemma.** Under the two opposite Cartan decompositions and the
compatible restricted Iwasawa decomposition, the two minimal
radicals of the common Levi and the centralizer in the Levi of
the split directions span the Levi.

**Proof.** The two ambient radicals are spanned by the directions
of the corresponding parabolic radical together with the embedded
directions of its minimal Levi radical. The common centralizer
does not change when the split directions are negated. Apply
the preceding two spanning lemmas. $`\square`$
