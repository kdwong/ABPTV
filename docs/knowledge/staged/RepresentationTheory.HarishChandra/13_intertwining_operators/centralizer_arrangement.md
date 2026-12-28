---
id: unitary_shimura.centralizer_arrangement
title: All chamber splittings and wall crossings from the centralizers
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.wall_from_centralizer
- unitary_shimura.sign_gradings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CentralizerArrangement
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.centralizer_arrangement
---

# All chamber splittings and wall crossings from the centralizers

**Theorem.** Under the hypotheses of the theorem on the
unoriented wall Levi for every form of the finite arrangement,
assume $`\gamma_i(o)=1`$ for all $`i`$. Let $`s,t`$ be the chambers
of $`o,-o`$. There is a family of parabolic splittings on Lie
subalgebras of $`\mathfrak g`$ indexed by the sign chambers.
Each is graded by every parameter of its chamber. The two ends
are opposite of degree $`J(o)`$, and every chamber has an opposite
in the family. For every adjacent inclusion of negative sets
there is a wall Levi with the specified complexified form.

**Proof.** Use the real grading construction in every chamber.
The positive summands are independent of the points chosen.
The endpoints therefore have gradings $`J(o),-J(o)`$, and their
graded graphs prove opposition. For each other chamber apply
the same reasoning to the negative of a defining point.
At each adjacent inclusion apply the theorem on the unoriented
wall Levi to the two chosen points. $`\square`$
