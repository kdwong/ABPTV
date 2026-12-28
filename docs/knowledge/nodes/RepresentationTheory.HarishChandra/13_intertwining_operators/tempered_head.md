---
id: unitary_shimura.tempered_head
title: The Langlands quotient from ordinary tempered exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.cartan_monoform
- harish_chandra.algebraic_generation
- harish_chandra.monoform_head
- harish_chandra.comparison_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedHead
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.tempered_head
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient from ordinary tempered exponents

Fix a real algebraic pair with the compact, Iwasawa and adapted basis hypotheses for algebraic generation. Assume the root, minimal wall and Cartan hypotheses of the monoformness theorem. Let $`E`$ be an irreducible admissible Levi module. Assume that $`E^\vee`$ satisfies the ordinary tempered exponent criterion. Let $`\nu`$ have strictly positive real part off the Levi, with the corresponding real character identity on the split summand.

**Theorem.** The normalized induction $`V=I_P(E,\nu)`$ and the induction $`D=I_P(E^\vee,-\nu)`$ are Harish-Chandra modules. The module $`D`$ is monoform. The module $`V`$ has a greatest proper submodule $`C`$. The quotient $`V/C`$ is irreducible and no proper submodule of $`V`$ admits a nonzero map to $`V/C`$. In particular $`V/C`$ is the unique irreducible quotient and occurs with multiplicity one.

**Proof.** Algebraic generation and the Iwasawa theorem apply for every twist of $`E^\vee`$. Its minimal coinvariants are nonzero by separation. The grading element acts by a scalar by irreducibility and admissibility. Apply the preceding monoformness theorem. Contragredience for normalized induction identifies $`D`$ with $`V^\vee`$. The theorem on a finitely generated module with monoform dual gives all assertions about the quotient. $`\square`$
