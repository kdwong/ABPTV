---
id: harish_chandra.reductive_centralizer_pair
title: The reductive pair centralizing a family of split directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.centralizer_pair
- harish_chandra.reductive_centralizer
- harish_chandra.relative_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ReductiveCentralizerPair
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.reductive_centralizer_pair
---

# The reductive pair centralizing a family of split directions

**Proposition.** Let $`(\mathfrak g,K)`$ have reductive
Lie algebra, compact real form $`U\subset K`$, and an involution
$`\theta`$ of $`\mathfrak g`$ with fixed algebra $`\mathfrak k`$.
Let $`D:V\to\mathfrak g`$ be a real linear family of
$`\theta`$-anti-invariant elements admitting a spanning family
of joint adjoint eigenvectors of real weights. Assume that a
conjugate-linear bracket-preserving map fixes $`D(V)`$ and
the real compact tangent generators, whose complex span is
$`\mathfrak k`$. For every subset $`B\subset V`$, the pair with
Lie algebra $`\mathfrak z_{\mathfrak g}(D(B))`$ and compact
group the Zariski closure of $`Z_U(D(B))`$ embeds as a closed
pair. Its two Lie algebras are reductive. Its compact Lie
algebra is exactly $`\mathfrak k\cap\mathfrak z_{\mathfrak g}(D(B))`$.

**Proof.** Apply [[node:harish_chandra.centralizer_pair|the centralizer construction]]
to $`D(B)`$. Its differential has image the stated intersection.
Indeed the inclusion follows from compatibility with the
Lie algebra embedding, and every element of the intersection
lifts by the tangent assertion of that construction.
Use [[node:harish_chandra.reductive_centralizer|reductivity of the centralizer and its fixed subalgebra]]
first on $`\mathfrak z_{\mathfrak g}(D(B))`$ and then on its
intersection with the fixed algebra. $`\square`$
