---
id: harish_chandra.positive_inverse
title: Inverse images by addition of positive summands
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graph_inverse
- harish_chandra.graded_graph
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveInverse
  declarations:
  - Langlands.HarishChandra.Parabolic.inverse_of_positive_sum
---

# Inverse images by addition of positive summands

**Proposition.** Let $`e_0=e\circ n`$ be compatible embeddings
of pairs. Suppose $`U,A,B`$ are graded splittings for $`e_0,e,n`$
of respective degrees $`a,c,d`$. Assume

$$
\mathfrak n_{\mathfrak g}(e_0(a))
=\mathfrak n_{\mathfrak g}(e(c))
+e\big(\mathfrak n_{\mathfrak l}(n(d))\big).
$$

Then $`U`$ is the inverse image of $`B`$ in $`A`$.

**Proof.** Given $`X\in\mathfrak g`$ and $`Y\in\mathfrak m`$, membership
of $`X-e_0(Y)`$ in the left hand side is equivalent to the existence
of $`Z\in\mathfrak l`$ such that
$`X-e(Z)\in\mathfrak n_{\mathfrak g}(e(c))`$ and
$`Z-n(Y)\in\mathfrak n_{\mathfrak l}(n(d))`$. Indeed, for a
decomposition $`X-e_0(Y)=V+e(W)`$ take $`Z=W+n(Y)`$. The reverse
direction follows by addition. Now use the three graded graphs
and the lemma on their composition. $`\square`$
