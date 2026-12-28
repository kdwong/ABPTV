---
id: unitary_shimura.bruhat_weights
title: The real parts of the Bruhat exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_exponent
- harish_chandra.jacquet_ordinary
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatWeights
  declarations:
  - Langlands.RealCoveringGroups.bruhat_weights
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The real parts of the Bruhat exponents

**Proposition.** In the notation of
[[node:unitary_shimura.weyl_exponent|the strict Weyl inequality]],
let $`F_i`$ be subspaces of the full dual of a complex vector space
with operator $`A`$. Suppose $`F_{i+1}`$ is spanned modulo $`F_i`$ by
generalized weight vectors for $`-A^t`$ with real parts

$$
 -\mathrm{Re}\chi+(w\xi)(a)-\xi(a)-
 \sum_{\alpha\in J}c_\alpha(w\alpha)(a)-d.
$$

Here $`w`$ is a minimal coset representative, $`c_\alpha\ge0`$, $`d\ge0`$,
and $`d>0`$ if $`w=1`$. Then the strict bound required in the
[[node:harish_chandra.jacquet_ordinary|ordinary exponent criterion]]
holds on every one of these quotients.

**Proof.** Apply the strict Weyl inequality, including its tempered
correction term, to every spanning vector. $`\square`$
