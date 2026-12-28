---
id: harish_chandra.affine_monoform
title: A criterion for monoformness using generic ordinary exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_leading
- harish_chandra.minimal_monoform
- harish_chandra.transport_torsion_tests
- harish_chandra.evaluation_spectrum
- harish_chandra.submodule_lie_generation
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineMonoform
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.affine_monoform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A criterion for monoformness using generic ordinary exponents

**Theorem.** In [[node:harish_chandra.evaluation_spectrum]], let the
inducing module $`E`$ be irreducible with nonzero ordinary minimal
Levi quotient. Assume the minimal Levi directions are root vectors
and that $`a`$ acts by $`\omega`$ on $`E`$. Take the ray with endpoint
$`\chi=\nu_0(a)+\rho_P(a)+\omega`$, the normalized evaluation exponent.
Assume finite generation over the minimal nilradical of the canonical
induction at zero and on the prescribed uncountable set. Then the
canonical induction at zero is monoform, meaning that every nonzero
homomorphism from a submodule to that induction is injective.

**Proof.** At each parameter the equivalence with compact induction
intertwines the nilradical actions and respects evaluation.
Finite generation passes to the compact realization. Apply
[[node:harish_chandra.evaluation_spectrum]] there. By
[[node:harish_chandra.transport_torsion_tests]], the polynomial
tests so obtained hold on the canonical induction. The two given
spanning families define identical powers of the nilradical.
Now [[node:harish_chandra.minimal_monoform]] applies. $`\square`$
