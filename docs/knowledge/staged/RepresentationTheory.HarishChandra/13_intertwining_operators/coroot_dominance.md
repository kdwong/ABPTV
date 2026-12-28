---
id: unitary_shimura.coroot_dominance
title: Passage from restricted to complex dominance
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.coroot_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CorootDominance
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.IsCorootProjection.dominant
  - Langlands.RealCoveringGroups.StandardIntegral.IsCorootProjection.dominant_re
---

# Passage from restricted to complex dominance

**Lemma.** Suppose the bases have compatible coroot projections. A complex linear form vanishing on the compact directions takes real nonnegative values on all positive complex coroots if it does so on the simple restricted coroots. The same implication holds for nonnegativity of the real parts alone.

**Proof.** Apply the linear form to the projection formula for each complex simple coroot. Then use that every positive coroot is a sum of simple coroots. In the second assertion take real parts before adding. $`\square`$
