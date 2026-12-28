---
id: unitary_shimura.affine_standard_modules
title: Long image and Weyl products from generic relative ordinary exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.monoform_standard_modules
- harish_chandra.algebraic_generation
- harish_chandra.affine_monoform
- harish_chandra.iwasawa_grading
- harish_chandra.normalizer_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AffineStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.affine_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Long image and Weyl products from generic relative ordinary exponents

**Theorem.** Impose the geometric, dualizing and compact hypotheses
of §§24 and 34. Let $`E`$ be irreducible and admissible. Consider
an affine line $`\lambda_z`$ with $`\lambda_0=-\nu`$. In the compact
realization of $`D_z=I_P(E^\vee,\lambda_z)`$ let $`U`$ be the kernel
of evaluation at one. Let $`a`$ be the parabolic grading element,
$`\mathfrak u`$ the minimal nilradical and $`\chi`$ the normalized
evaluation exponent of $`D_0`$ at $`a`$. Suppose that on an uncountable
set every eigenvalue of the transpose action of $`a`$ on
$`U/\mathfrak u_zU`$ belongs to a fixed countable family of affine
functions whose constant terms avoid $`\chi-\mathbb R_{\geq0}`$.
Then the standard operators admit a simultaneous normalization with
the long-image and length-additive Weyl product conclusions of
[[node:unitary_shimura.monoform_standard_modules]].

**Proof.** Apply [[node:harish_chandra.algebraic_generation]] at each
point of the line. The ambient Iwasawa decomposition gives finite
generation over the minimal nilradical, and the Levi decomposition
gives a nonzero first ordinary quotient of $`E^\vee`$. Apply
[[node:harish_chandra.affine_monoform]] and then
[[node:unitary_shimura.monoform_standard_modules]]. $`\square`$
