---
id: harish_chandra.central_lift
title: Lifting a parabolic splitting through a central extension
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_positive
- harish_chandra.graded_compact_sum
- harish_chandra.graded_graph
- harish_chandra.opposite_graph
- harish_chandra.central_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralLift
  declarations:
  - Langlands.HarishChandra.Parabolic.central_lift
---

# Lifting a parabolic splitting through a central extension

**Theorem.** Let $`r:\mathfrak g_1\to\mathfrak g`$ and
$`s:\mathfrak m_1\to\mathfrak m`$ be split central projections of
pairs with sections $`j,n`$. Let the two Levi embeddings satisfy
$`re_1=es`$ and $`e_1n=je`$. Suppose $`\ker r\subseteq e_1(\mathfrak m_1)`$.
Let $`a\in\mathfrak z(\mathfrak m)^C`$, and suppose $`A`$ is a
parabolic splitting graded by $`a`$. There exists a parabolic
splitting $`B`$ on a Lie subalgebra of $`\mathfrak g_1`$ graded
by $`na`$, together with a parabolic projection from $`B`$ to $`A`$.

**Proof.** The section carries $`a`$ to an invariant central
element of $`\mathfrak m_1`$, since the complementary summand
is central. The sum of $`e_1(\mathfrak m_1)`$ and the positive
subspace for $`e_1na`$ contains the image under $`j`$ of the
original parabolic and contains $`\ker r`$. The compact sum
therefore follows from the compact sum for $`A`$ and compatibility
of $`j`$ with the compact embedding. Conversely a compact vector
in this sum projects under $`r`$ to a compact vector of $`A`$,
hence to the image of the compact Levi of $`A`$. Its lift by $`j`$
is the original compact vector, and the section $`n`$ takes the
compact Levi into the larger compact Levi. Apply the graded
compact sum criterion and the proposition on projection between
graded parabolics. $`\square`$
