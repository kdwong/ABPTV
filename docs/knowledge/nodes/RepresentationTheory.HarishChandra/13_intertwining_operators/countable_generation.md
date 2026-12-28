---
id: unitary_shimura.countable_generation
title: Finite generation of a pair of normalized inductions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.generation_from_truncation
- unitary_shimura.countable_cells
- harish_chandra.comparison_induction
- harish_chandra.dual_admissible
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableGeneration
  declarations:
  - Langlands.RealCoveringGroups.generated_pair
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation of a pair of normalized inductions

**Theorem.** Let $`E`$ be an admissible module of a Levi pair and $`\nu`$ an invariant character vanishing on the compact Lie algebra. Let $`I=I_P(E,\nu)`$ and $`D=I_P(E^\vee,-\nu)`$ in the algebraic compact realization. Assume a countable localized cell filtration for the full minimal torsion dual of $`D`$, finite-dimensional first coinvariants of $`E^\vee`$ for the inducing directions, and an infinitesimal Iwasawa decomposition for the ambient minimal nilradical $`\mathfrak u`$. Assume that ordinary exponents of all submodules of $`D`$ along its integral grading element have real parts in one bounded interval. Then $`I`$ and $`D`$ are finitely generated over $`U(\mathfrak g)`$.

**Proof.** The linear span of the inducing operators is finite dimensional, being contained in the image of the Levi Lie algebra. Countability of the cell filtration gives finite dimension of $`D/\mathfrak uD`$. Compact reciprocity gives admissibility of both inductions, and the invariant pairing identifies $`D`$ with the finite contragredient of $`I`$. Apply the generation theorem for contragredient pairs. $`\square`$
