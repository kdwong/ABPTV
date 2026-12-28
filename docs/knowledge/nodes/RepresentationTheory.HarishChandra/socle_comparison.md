---
id: harish_chandra.socle_comparison
title: Comparison of maps from the head to the socle
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.simple_image
- harish_chandra.head_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.SocleComparison
  declarations:
  - Langlands.HarishChandra.range_le_of_head_multiplicity
  - Langlands.HarishChandra.scalar_of_head_multiplicity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Comparison of maps from the head to the socle

**Proposition.** Let $`\pi,\tau`$ be representations of a monoid over a field $`k`$. Let $`T:\pi\to\tau`$ have greatest proper kernel and suppose that $`J=T(\pi)`$ is the least nonzero submodule of $`\tau`$. If every homomorphism to $`J`$ from a proper submodule of $`\pi`$ vanishes, then every homomorphism $`U:\pi\to\tau`$ has image contained in $`J`$. If every automorphism of $`J`$ is scalar, there is a unique $`a\in k`$ with $`U=aT`$.

**Proof.** Suppose $`U\ne0`$. The image of $`U`$ contains $`J`$. The map $`U^{-1}(J)\to J`$ is onto, so $`U^{-1}(J)`$ must be the entire source. Both $`U`$ and $`T`$ therefore induce surjections onto $`J`$. Since $`J`$ is irreducible, the [[node:harish_chandra.simple_image|simple quotient theorem]] gives an automorphism of $`J`$ relating the two surjections. If this automorphism is scalar, $`U=aT`$ for some $`a`$. The same conclusion holds with $`a=0`$ for $`U=0`$, and $`T\ne0`$ gives uniqueness. $`\square`$
