---
id: harish_chandra.transport_long
title: The canonical Langlands quotient after changing the two realizations
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.transfer_line
- harish_chandra.head_range
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TransportLong
  declarations:
  - Langlands.HarishChandra.GK.transport_long
---

# The canonical Langlands quotient after changing the two realizations

**Proposition.** Suppose $`D:V\to O`$ spans the one-dimensional
space of intertwiners between two representations of the joint
monoid of a pair. Suppose that $`\ker D`$ is the greatest proper
submodule and $`\mathrm{im}D`$ is the least nonzero submodule.
Let $`a:V\to X`$ and $`b:O\to Y`$ be isomorphisms with the joint
representations of two modules of the pair. Every nonzero
intertwiner $`T:X\to Y`$ spans the space of such maps and satisfies

$$
\ker T=\mathrm{rad}X,\qquad
\mathrm{im}T=\mathrm{soc}Y .
$$

The head of $`X`$ and socle of $`Y`$ are irreducible. There is a
unique isomorphism from the head onto the socle inducing $`T`$.
For every surjection $`q:X\to L`$ onto a simple module there is
a unique isomorphism $`L\to\mathrm{im}T`$ over $`X`$.

**Proof.** By the transfer theorem, $`T`$ is a nonzero multiple
of $`bDa^{-1}`$ with greatest proper kernel and least nonzero
image. The radical and socle therefore equal the kernel and
image. Apply the head and socle theorem. The kernel of any
simple quotient is maximal proper, hence coincides with
$`\ker T`$. The first isomorphism theorem gives the last
assertion, including uniqueness since $`q`$ is onto. $`\square`$
