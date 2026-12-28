---
id: harish_chandra.jacquet_induction
title: The Langlands quotient of a normalized induction from two Jacquet hypotheses
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_pairing
- harish_chandra.jacquet_image
- harish_chandra.jacquet_roots
- harish_chandra.jacquet_evaluation
- harish_chandra.jacquet_character
- harish_chandra.dual_simplicity
- harish_chandra.standard_finiteness
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetInduction
  declarations:
  - Langlands.HarishChandra.Jacquet.HasLeadingPairing
  - Langlands.HarishChandra.Parabolic.jacquet_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient of a normalized induction from two Jacquet hypotheses

**Definition.** The restricted pairing exists at $`\chi`$ if the grading
preserves the powers and the $`\chi`$-eigenspace in the completion of
the finite contragredient admits a pairing with the properties of
[[node:harish_chandra.jacquet_pairing|the restricted Casselman pairing]].

**Theorem.** Suppose $`P,\overline P`$ are opposite parabolic splittings
with common Levi and grading element $`a`$. Assume the reductivity conditions
of [[node:harish_chandra.jacquet_evaluation|the dual evaluation proposition]].
Let $`E`$ be an irreducible admissible Levi module, let $`\nu`$ be invariant
under the compact Levi and vanish on its Lie algebra, and put
$`\chi=\rho_P(a)-\nu(a)-\omega_E(a)`$, where $`a`$ acts by $`\omega_E(a)`$ on $`E`$.
Suppose the following two conditions hold.

1. On the kernel of evaluation on $`I_P(E^\vee,-\nu)`$ modulo the action
   of $`\mathfrak n`$ on this induction there is a polynomial annihilator
   with no zero in $`\chi-\mathbb R_{\ge0}`$.
2. The restricted pairing for $`I_P(E,\nu)`$ exists at $`\chi`$.

Then there exists a morphism $`T:I_P(E,\nu)\to I_{\overline P}(E,\nu)`$
whose kernel is the greatest proper submodule. Its image is irreducible
and isomorphic over the source to each irreducible quotient. It has
multiplicity one in the sense that no proper submodule of the source
has a nonzero map to it. The source and image are Harish-Chandra modules.

**Proof.** Transfer dual evaluation and the annihilator by
[[node:harish_chandra.jacquet_evaluation|the dual evaluation proposition]].
The transferred map is nonzero since it is onto a nonzero finite
contragredient. [[node:harish_chandra.jacquet_character|The character calculation]]
and transposition give its weight and Levi identities. Apply
[[node:harish_chandra.jacquet_image|the algebraic image theorem]]
using the positive generators of the nilradical. Compact restriction
gives admissibility. Finite generation follows from the greatest
proper submodule. $`\square`$
