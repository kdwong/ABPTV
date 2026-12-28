---
id: harish_chandra.affine_leading
title: Ordinary eigenforms and monoformness at the distinguished parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.evaluation_spectrum
- harish_chandra.transport_torsion_tests
- harish_chandra.minimal_monoform
- harish_chandra.leading_quotient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineMonoform
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.affine_leading
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary eigenforms and monoformness at the distinguished parameter

**Proposition.** In the compact family of
[[node:harish_chandra.evaluation_spectrum]], assume that the
inducing module is irreducible with nonzero ordinary minimal Levi
quotient and that its minimal Levi directions are root vectors.
Let $`a`$ act on that module by $`\omega`$. Assume finite generation
over the minimal nilradical at zero and at each point of the
given uncountable parameter set. Use the normalized evaluation
weight $`\chi`$ as endpoint of the ray. Then the induction at zero
is monoform and every minimal ordinary eigenform
for the grading with weight $`\chi-t`$, $`t\ge0`$, factors through evaluation.
Here $`\chi=\nu_0(a)+\rho_P(a)+\omega`$ is the weight on the inducing
module.

**Proof.** Apply [[node:harish_chandra.evaluation_spectrum]] and
[[node:harish_chandra.transport_torsion_tests]] to the canonical induction.
For a functional $`f`$ of nilradical torsion there is a polynomial $`p`$
with no zeros on the stated ray and $`f(p(a)v)=0`$ on the kernel of
evaluation. The first assertion follows from
[[node:harish_chandra.minimal_monoform]]. An ordinary eigenform has
torsion order at most one. For this form the same equality reads
$`p(\chi-t)f(v)=0`$, proving the second assertion. $`\square`$
