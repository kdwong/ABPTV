---
id: harish_chandra.relative_spectrum
title: Ordinary exponents on an invariant subspace in an affine family
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_spectrum
- harish_chandra.submodule_lie_generation
- harish_chandra.jacquet_torsion
- harish_chandra.powers_morphism
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeSpectrum
  declarations:
  - Langlands.HarishChandra.Jacquet.relative_spectrum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary exponents on an invariant subspace in an affine family

**Proposition.** Let $`\mathfrak u`$ be a finite-dimensional nilpotent complex Lie
algebra. Let $`\sigma_z,A_z,B_z`$ be affine families as in
[[node:harish_chandra.affine_spectrum]]. Let $`U\subset V`$ be a subspace
invariant under the three actions at every $`z`$. Suppose that $`V`$ is
finitely generated over $`U(\mathfrak u)`$ at zero and at every point of
an uncountable set $`D`$. For $`z\in D`$, suppose that every eigenvalue of the
transpose of $`B_z`$ on $`(U/\mathfrak u_z U)^*`$ belongs to
$`\lbrace a_i+zb_i:i\in I\rbrace`$ for a countable set $`I`$ with
$`a_i\notin\chi-\mathbb R_{\geq0}`$. For each $`\mathfrak u_0`$-torsion form
$`f`$ on $`V`$, there exists $`p\in\mathbb C[X]`$ having no zero on that ray
such that $`f(p(B_0)U)=0`$.

**Proof.** The restricted Lie actions are finitely generated at the
indicated points by [[node:harish_chandra.submodule_lie_generation]].
Every form on $`U`$ extends linearly to $`V`$. The two equations for the
extension need only hold on $`U`$. Fix $`j`$ such that
$`f(\mathfrak u_0^j V)=0`$. Apply [[node:harish_chandra.affine_spectrum]]
to the restrictions at order $`j`$. The inclusion $`U\hookrightarrow V`$
intertwines polynomial functions of $`B_0`$ and maps
$`\mathfrak u_0^j U`$ into $`\mathfrak u_0^j V`$. The assertion follows. $`\square`$
