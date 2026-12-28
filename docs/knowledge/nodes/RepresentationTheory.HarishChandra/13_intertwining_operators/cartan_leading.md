---
id: unitary_shimura.cartan_leading
title: Leading eigenforms from the tempered criterion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_relative
- harish_chandra.affine_leading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanMonoform
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.cartan_leading
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Leading eigenforms from the tempered criterion

**Theorem.** Assume the geometric hypotheses of
[[node:unitary_shimura.tempered_relative]] for the grading
$`a`$ and the minimal nilradical $`\mathfrak u`$. Assume the
irreducible admissible $`E`$ satisfies the ordinary tempered
criterion and has nonzero minimal coinvariants. Suppose the
normalized real parameter is negative off the Levi. For every
compatible twist assume finite generation of the canonical
induction over $`U(\mathfrak u)`$. Write $`I=I_P(E,\nu)`$, and let $`\omega`$ denote the scalar by which $`a`$ acts on $`E`$. Then $`I`$ is
monoform, and every linear form on $`I/\mathfrak u I`$ of weight
$`\nu(a)+\rho_P(a)+\omega-t`$ for real $`t\ge0`$ vanishes on the
image of the kernel of evaluation.

**Proof.** Vary the character along the Killing form of $`a`$.
The countable set of intercepts in
[[node:unitary_shimura.tempered_relative]] has real parts strictly
greater than that of the displayed weight. Apply
[[node:harish_chandra.affine_leading]] to the compact realization
of this family at zero. $`\square`$
