---
id: unitary_shimura.restricted_iwasawa_of_involution
title: Restricted Iwasawa coordinates from the two minimal gradings
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan_of_involution
- unitary_shimura.restricted_iwasawa_gradings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawaOfInvolution
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.restricted_iwasawa_of_involution
---

# Restricted Iwasawa coordinates from the two minimal gradings

**Theorem.** Let $`C,F`$ be opposite Cartan refinements whose real
split embeddings differ by sign. Suppose that for each refinement
one interior direction grades its minimal nilradical positively.
Assume the involution and real form hypotheses of the construction
of split Cartan coordinates for $`C`$, and suppose the real structure
fixes the chosen compact directions. Then there is a compact basis
in the real span of those directions and a restricted Iwasawa
decomposition with the following properties.

* The compact real form has the prescribed image.
* The split embedding is $`-H_C=H_F`$ on real directions.
* The weights are normalized by the simple coroots.
* The two minimal radicals have the prescribed complex spans.

**Proof.** Construct the split Cartan using the involution of $`C`$.
Since the real structure is additive, it also fixes the translates
of $`-H_C`$. Apply the construction from the two gradings. The change
of compact directions preserves the real group with its map to $`K`$,
the split embedding and the fundamental weights. $`\square`$
