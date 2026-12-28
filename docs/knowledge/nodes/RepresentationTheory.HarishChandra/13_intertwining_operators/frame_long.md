---
id: unitary_shimura.frame_long
title: The Langlands image by ordinary opposite exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_induction
- unitary_shimura.chamber_generators
- harish_chandra.frame_exponents
- harish_chandra.comparison_induction
- harish_chandra.leading_vanishing
- harish_chandra.monoform_long
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FrameLong
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.frame_vanishing
  - Langlands.RealCoveringGroups.StandardIntegral.frame_long
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands image by ordinary opposite exponents

**Theorem.** Let $`P,\bar P`$ be opposite parabolics with Levi
$`M`$ and grading $`a`$. Take a Cartan chamber in each orientation
and the grading line of $`a`$. Suppose the two minimal radicals
admit a simultaneous perturbation and the opposite frames of
[[node:harish_chandra.frame_exponents]]. Let $`E`$ be an irreducible
admissible Levi module. Assume the ordinary tempered inequalities
for $`E^\vee`$ in the first orientation and $`E`$ in the second, and
the corresponding negative character equations for $`-\nu`$ and
$`\nu`$ with the same strictly positive $`\xi`$.

Write $`V=I_P(E,\nu)`$, $`D=I_P(E^\vee,-\nu)`$ and $`O=I_{\bar P}(E,\nu)`$.
Then $`V,D`$ are Harish-Chandra modules, $`O`$ is monoform, and
$`\mathrm{Hom}(C,O)=0`$ for every proper submodule $`C`$ of $`V`$.
There exists a nonzero
map $`T:V\to O`$ spanning $`\mathrm{Hom}(V,O)`$, with greatest
proper kernel and least nonzero image. In particular its image is
irreducible.

**Proof.** The grading line reverses sign with the grading. Apply
[[node:unitary_shimura.chamber_induction]] first to $`D`$ and then
to $`O`$. The first application gives the factorization of ordinary
forms of weight $`\rho_P(a)-\nu(a)-\omega-t`$ through evaluation
for $`t\ge0`$, where $`a`$ acts by $`\omega`$ on $`E`$. The second gives
monoformness of $`O`$. The canonical compact pairing identifies $`D`$
with $`V^\vee`$. The two Iwasawa filtrations give finite generation
over the two minimal nilradicals on the requisite sides, so
[[node:harish_chandra.frame_exponents]] applies to every submodule
of $`V`$. Now [[node:harish_chandra.leading_vanishing]] implies
vanishing of all maps from a proper submodule of $`V`$ to $`O`$.
Conclude by [[node:harish_chandra.monoform_long]]. $`\square`$
