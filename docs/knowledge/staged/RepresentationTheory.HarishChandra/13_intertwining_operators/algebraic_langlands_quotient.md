---
id: unitary_shimura.algebraic_langlands_quotient
title: The Langlands quotient of a normalized parabolic induction
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_long
- unitary_shimura.unitary_tempered
- unitary_shimura.chamber_grading
- unitary_shimura.chamber_trace
- harish_chandra.half_sum_conjugation
- harish_chandra.proper_maps
- harish_chandra.simple_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AlgebraicLanglandsQuotient
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.algebraic_langlands_quotient
---

# The Langlands quotient of a normalized parabolic induction

**Theorem.** Fix a proper parabolic and its opposite with common
Levi in a real reductive pair, with compatible Cartan and Iwasawa
decompositions in both orientations. Let the compact centralizer of
the grading $`a`$ be the compact Levi. Take opposite minimal split
directions $`H_y`$ and $`-H_y`$. Use a compact representative of the
longest Levi element carrying the two minimal Levi radicals into
one another and inducing the opposition permutation on the simple
Levi roots. Assume the real compact Levi is Zariski dense.

Let $`E`$ be any irreducible unitarizable Harish-Chandra module for
the Levi satisfying the normalized tempered exponent condition for
its minimal radical. Let $`\nu`$ be a compact-invariant character
trivial on the compact algebra such that
$`\mathrm{Re}\nu(H_y)=\mathrm{Re}\kappa(a,H_y)`$.
Write $`I=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$ for the normalized
algebraic inductions. Both are Harish-Chandra modules.
There exists a nonzero intertwiner $`T:I\to O`$. Every such
intertwiner satisfies

$$
 \ker T=\mathrm{rad}\thinspace I,\qquad
 \mathrm{im}T=\mathrm{soc}\thinspace O\simeq I/\mathrm{rad}\thinspace I .
$$

The image is irreducible. Every proper submodule of $`I`$ is
annihilated by $`T`$ and admits no nonzero morphism to $`O`$. Every
intertwiner $`I\to O`$ is a unique scalar multiple of $`T`$. For each
surjection $`q:I\to L`$ onto a simple representation there is a
unique isomorphism $`L\to\mathrm{im}T`$ whose composite with
$`q`$ is the corestriction of $`T`$.

The opposite module $`O`$ is monoform. This means that $`O\ne0`$
and every nonzero morphism from a submodule of $`O`$ to $`O`$ is
injective.

**Proof.** Let $`\xi`$ be the real Killing weight of $`a`$. The
grading proposition gives its strict positivity off the Levi.
Unitarity and the compact representative give the two tempered
exponent conditions from the one on $`E`$. Transport the minimal
Levi half trace to the opposite chamber and decompose both full
minimal traces. The normalized real shifts are
$`-y(\xi)-y(\rho_M)`$ in both cases. Apply the intrinsic long
operator theorem for these exponents. Its vanishing statement for
proper submodules shows that the kernel of every nonzero
intertwiner contains every proper submodule, so the image is
simple. Each simple quotient has this same kernel by maximality.
Passing to the quotient gives the required isomorphism, unique
by surjectivity. $`\square`$
