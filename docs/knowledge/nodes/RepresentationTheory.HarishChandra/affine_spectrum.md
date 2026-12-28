---
id: harish_chandra.affine_spectrum
title: Specialization of a countable set of affine exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.power_specialization
- harish_chandra.ordinary_factors
- harish_chandra.shifted_factors
- harish_chandra.factor_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.AffineSpectrum
  declarations:
  - Langlands.HarishChandra.Jacquet.affine_spectrum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Specialization of a countable set of affine exponents

**Theorem.** Let $`\sigma_z`$ have an affine strictly positive grading as in the specialization theorem, and suppose the action at $`0`$ is finitely generated over $`U(\mathfrak u)`$. Suppose a second affine operator $`B_z`$ grades a spanning family of $`\mathfrak u`$ with fixed weights in a finite set $`S\subset\mathbb R_{\ge0}`$. Assume that at uncountably many $`z`$ the module is finitely generated over $`U(\mathfrak u)`$ and all ordinary exponents of $`B_z`$ have the form $`a_i+zb_i`$ with $`i`$ in a fixed countable set $`I`$. If $`a_i\notin\chi-\mathbb R_{\ge0}`$ for every $`i`$, then for every $`j`$ there exists a polynomial $`p`$ nonzero throughout $`\chi-\mathbb R_{\ge0}`$ with $`p(B_0)V\subseteq\mathfrak u_0^j V`$.

**Proof.** Take the depth $`d`$ given by the specialization theorem for $`j`$. At the specified parameters the quotient by the $`d`$th power is finite dimensional. Its eigenvalues have the indicated form with finite sums of elements of $`S`$ added. The enlarged index set is countable. The ordinary factor lemma gives an annihilating product at each parameter, and a single finite list suffices at uncountably many parameters. For every fixed vector, application of this product is a polynomial section. Specialization proves the inclusion. No shifted constant term meets the forbidden ray since the shifts are nonnegative. $`\square`$
