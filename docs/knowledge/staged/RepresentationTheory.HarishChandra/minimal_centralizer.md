---
id: harish_chandra.minimal_centralizer
title: The minimal Levi pair and its split summand
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.reductive_centralizer_pair
- harish_chandra.stabilizer_vanishing
- harish_chandra.split_levi_involution
- harish_chandra.complex_span_parts
- harish_chandra.relative_centralizers
- harish_chandra.restrict_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalCentralizer
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.minimal_centralizer
---

# The minimal Levi pair and its split summand

**Proposition.** Retain the assumptions of
[[node:harish_chandra.reductive_centralizer_pair|the reductive centralizer proposition]].
Suppose that the elements of $`D(V)`$ commute, that the
conjugate-linear map fixes $`\mathrm{Ad}(U)D(V)`$, and
that every $`\theta`$-anti-invariant element centralizing
$`D(V)`$ belongs to the complex span of $`D(V)`$. Suppose the
nonzero joint weights are multiples of forms $`\gamma_i`$
and that $`\gamma_i(o)\ne0`$ for all $`i`$ at some $`o\in V`$.

There exists a closed reductive pair $`e:(\mathfrak m,C) \hookrightarrow(\mathfrak g,K)`$ with
$`\mathfrak m=\mathfrak z_{\mathfrak g}(D(V))`$ and
$`e(C)=Z_K(D(V))`$, with the full compact intersection on Lie algebras.
The map $`D`$ factors as $`eJ`$. For
$`Y(v,w)=J(v)+\mathrm iJ(w)`$ the pair satisfies the split
Levi conditions, and every regular $`D(x)`$, meaning
$`\gamma_i(x)\ne0`$ for all $`i`$, has Lie centralizer $`\mathfrak m`$.

**Proof.** Centralize the full set of split directions by the
reductive centralizer proposition. The vanishing theorem on
compact stabilizers identifies the image of the group with
the full algebraic stabilizer. Commutativity puts $`D(V)`$ in
the Lie centralizer, defining $`J`$. Each $`J(v)`$ is central and
fixed by $`C`$. The zero joint weights are exactly the weights
vanishing on any regular $`x`$, so the Lie centralizer of
$`D(x)`$ equals the common centralizer. Restrict $`\theta`$ to
the centralizer of $`D(o)`$. Its fixed algebra is the compact
intersection. Its anti-invariant elements are exactly the
$`Y(v,w)`$ by the span hypothesis and real linearity. Apply
[[node:harish_chandra.split_levi_involution|the split Levi criterion]].
$`\square`$
