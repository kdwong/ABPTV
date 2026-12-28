---
id: unitary_shimura.standard_long_operator
title: The long operator with the Levi opposition constructed
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.algebraic_langlands_quotient
- unitary_shimura.chamber_opposition
- unitary_shimura.chamber_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardLongOperator
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.standard_long_operator
---

# The long operator with the Levi opposition constructed

**Theorem.** Let $`P,\bar P`$ be opposite parabolics with the same
Levi $`L`$, with opposite real split coordinates $`H_y,-H_y`$ and
a compatible restricted Iwasawa decomposition. Assume the compact
Levi is the stabilizer of the grading $`a`$ and its chosen real form
is Zariski dense. Let $`E`$ be any irreducible unitarizable
Harish-Chandra module for $`L`$ satisfying the normalized tempered
exponent criterion for the first minimal Levi radical, whose
generators are real. Let $`\nu`$ be an invariant character trivial
on the compact Lie algebra with
$`\mathrm{Re}\nu(H_y)=\mathrm{Re}\kappa(a,H_y)`$.
Put $`I=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$.

Both inductions, the head of $`I`$ and the socle of $`O`$ are
Harish-Chandra modules. Every proper submodule of $`I`$ has zero
space of morphisms to $`O`$. The space of morphisms $`I\to O`$ has
dimension one. For each nonzero such morphism $`T`$ its kernel is
the greatest proper submodule and its image is irreducible.
The map $`T`$ determines the unique identification of the head of
$`I`$ with the socle of $`O`$ compatible with $`T`$. For every surjection
$`q:I\to V`$ onto an irreducible module there is a unique isomorphism
from $`V`$ to the image of $`T`$ whose composite with $`q`$ agrees with
the corestriction of $`T`$.

The opposite module $`O`$ is monoform. This means that $`O\ne0`$
and every nonzero morphism from a submodule of $`O`$ to $`O`$ is
injective.

**Proof.** The Killing weight of the grading is dominant with
zero simple set the simple Levi roots. The preceding opposition
theorem constructs the compact representative and the change of
directions, exchanges the radicals, and preserves the half trace.
The split direction of the opposite grading equals $`-a`$ in the
ambient restricted decomposition. Apply the Langlands quotient
theorem with these choices. $`\square`$
