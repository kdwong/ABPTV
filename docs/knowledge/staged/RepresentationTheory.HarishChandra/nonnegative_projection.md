---
id: harish_chandra.nonnegative_projection
title: The Levi projection of a nonnegative minimal weight
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_trace_sum
- harish_chandra.positive_brackets
- harish_chandra.graded_semisimple
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.NonnegativeProjection
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.nonnegative_projection
---

# The Levi projection of a nonnegative minimal weight

**Lemma.** Let $`\mathfrak p`$ and its opposite have common Levi $`\mathfrak l`$ and grading $`a`$. Let $`\mathfrak u_M`$ be a subalgebra of $`\mathfrak l`$. Suppose that the positive subspace of $`\mathrm{ad}H`$ in $`\mathfrak g`$ is the sum of the radical of $`\mathfrak p`$ and the image of $`\mathfrak u_M`$, and that the centralizer of $`H`$ is contained in the centralizer of $`a`$. Every vector with nonnegative real weight for $`H`$ lies in $`\mathfrak p`$ and projects to the normalizer of $`\mathfrak u_M`$.

**Proof.** A positive weight vector projects into $`\mathfrak u_M`$ by the prescribed sum. A zero weight vector lies in $`\mathfrak l`$ by the centralizer condition. Its bracket with each member of $`\mathfrak u_M`$ is in the positive subspace for $`H`$, so its Levi projection belongs to $`\mathfrak u_M`$. This is the normalizer condition. $`\square`$
