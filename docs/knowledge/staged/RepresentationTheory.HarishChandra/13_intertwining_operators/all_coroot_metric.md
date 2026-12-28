---
id: unitary_shimura.all_coroot_metric
title: The Killing metric on all restricted root lines
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_metric
- unitary_shimura.ambient_representatives
- unitary_shimura.split_coroot_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AllCorootMetric
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.all_coroot_metric
---

# The Killing metric on all restricted root lines

**Lemma.** Let $`B:X\to X^*`$ be the inverse of the real Killing
identification in the split Cartan coordinates of a Cartan
refinement. For every restricted root $`\alpha`$ there is a real
number $`d_\alpha>0`$ such that for all $`\mu\in X`$,

$$
2\langle\mu,\alpha^\vee\rangle
=d_\alpha(B\mu)(\alpha).
$$

**Proof.** Every restricted reflection has a representative, so
it preserves the Killing form on the split Cartan subspace.
The restriction to the semisimple ideal is its own Killing form.
All the absolute roots have real values on the real split
directions. The coroot $`\alpha^\vee`$ is nonzero, since it takes
the value $`2`$ on $`\alpha`$. It therefore takes a nonzero value on
at least one simple root, which occurs as a restriction of an
absolute root. Consequently its squared Killing length $`d_\alpha`$
is positive by the sum of squares formula. Apply the reflection
identity for the coroot and evaluate on $`B\mu`$. $`\square`$
