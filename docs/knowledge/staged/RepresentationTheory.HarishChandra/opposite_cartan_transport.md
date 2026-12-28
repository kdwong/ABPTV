---
id: harish_chandra.opposite_cartan_transport
title: The Levi projection and positive radical under a Cartan involution
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.opposite_graph
- harish_chandra.positive_brackets
- harish_chandra.graded_nilradical
- harish_chandra.compact_negative_stability
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeCartanTransport
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_commutes
  - Langlands.HarishChandra.Parabolic.Opposite.transport_parabolic
  - Langlands.HarishChandra.Parabolic.Opposite.transport_radical
---

# The Levi projection and positive radical under a Cartan involution

**Lemma.** Let $`\theta`$ be a complex involution of a reductive
Lie algebra with fixed algebra $`\mathfrak k`$ and negative
eigenspace contained in the derived ideal. For a Harish-Chandra
pair with this compact algebra, $`\theta`$ commutes with the
adjoint action of every $`k\in K`$.

**Proof.** The positive eigenspace is stable by equivariance
of the embedding of $`\mathfrak k`$. The negative eigenspace is
stable by [[node:harish_chandra.compact_negative_stability]].
Apply the two identities to the sum of the two eigenspaces.
$`\square`$

**Lemma.** Let $`A,B`$ be opposite parabolic splittings with Levi
embedding $`e`$ and grading $`a`$. Suppose a complex Lie involution
$`\theta`$ sends $`e(a)`$ to $`-e(a)`$ and restricts to an automorphism
$`\phi`$ of the Levi. Then $`\theta`$ maps the parabolic algebra
of $`A`$ into that of $`B`$, carrying the Levi component $`X`$ to
$`\phi X`$. It carries the span of the positive radical directions
of $`A`$ onto the corresponding span for $`B`$.

**Proof.** The graph of the Levi projection is characterized
by the difference from the Levi component lying in the positive
subspace of the grading. Under $`\theta`$ this condition becomes
the same condition for the opposite grading. Taking the Levi
component equal to zero gives the assertion on the radical in
one direction. Interchange the splittings and use
$`\theta^2=1`$ for the converse. $`\square`$
