---
id: harish_chandra.generic_invariant
title: A criterion for generic irreducibility on a spectral line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_density
- harish_chandra.finite_projection
- harish_chandra.finite_saturation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericInvariant
  declarations:
  - Langlands.HarishChandra.generic_invariant
  - Langlands.HarishChandra.generic_irreducible
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A criterion for generic irreducibility on a spectral line

Let $`V`$ be countably spanned, with a fixed admissible rational
action of a reductive group $`K`$. Let $`\pi_z`$ be representations
of a monoid $`D`$ with all scalar matrix coefficients polynomial in
$`z\in\mathbb C`$. Suppose $`\pi_{z_0}`$ is irreducible and includes
the compact operators.

**Theorem.** Outside a countable set of parameters there is no
nonzero proper compact submodule invariant under $`\pi_z(D)`$.
Consequently, a family of actions containing $`K`$ for which every
invariant subspace is also invariant under $`\pi_z(D)`$ outside
a countable set is generically irreducible.

**Proof.** Choose a countable spanning family $`(v_i)`$. For each
pair $`i,j`$ choose a finite sum $`U_{ij}`$ of isotypic components
containing $`v_i`$ and $`v_j`$. By generic density the compressions
on $`U_{ij}`$ span all endomorphisms except for finitely many
parameters. Exclude the union of these exceptional sets.

For a nonzero invariant subspace $`B`$ let $`r`$ be a compact projection
onto $`B`$ and choose $`i`$ with $`rv_i\ne0`$. Since the projections onto
$`U_{ij}`$ are central, $`rv_i`$ lies in $`U_{ij}`$ for every $`j`$.
The preceding lemma yields $`U_{ij}\subset B`$. Thus $`v_j\in B`$ for
every $`j`$ and $`B=V`$. $`\square`$
