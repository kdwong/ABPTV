---
id: unitary_shimura.chamber_induction
title: Negative induction in a Cartan chamber
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_chamber
- unitary_shimura.chamber_generators
- unitary_shimura.chamber_weights
- unitary_shimura.chamber_grading
- unitary_shimura.minimal_chamber_walls
- unitary_shimura.cartan_leading
- harish_chandra.compact_real_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ChamberInduction
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.ordinary_nonzero
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.induced
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.negative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Negative induction in a Cartan chamber

**Proposition.** Choose a Cartan chamber
[[node:unitary_shimura.cartan_chamber]] and an irreducible admissible
Levi module $`E`$. Its quotient by the chosen minimal Levi nilradical
is nonzero. For every compatible character $`\mu`$ the normalized
induction $`I_P(E,\mu)`$ is a Harish-Chandra module. Suppose moreover
that the grading line exists, that $`E`$ has tempered ordinary
exponents, that $`a`$ acts on $`E`$ by $`\omega`$, and that
$`\mathrm{Re}(\mu+\rho_P-r)=-\xi-\rho_M`$ on the real split
coordinates, where $`r`$ is the minimal half trace and $`\xi`$ is
strictly positive off the Levi. The induction is monoform. Every
minimal ordinary eigenform on the lower ray from
$`\mu(a)+\rho_P(a)+\omega`$ factors through evaluation.

**Proof.** Separation for the Levi Iwasawa decomposition implies
that a zero quotient forces $`E=0`$. The second assertion follows
from [[node:harish_chandra.compact_real_generation]]. Consequently all
inductions in the grading family are finitely generated over
the minimal nilradical by the Iwasawa filtration theorem. The simple
wall identities follow from [[node:unitary_shimura.minimal_chamber_walls]]. Apply
[[node:unitary_shimura.cartan_leading]]. $`\square`$
