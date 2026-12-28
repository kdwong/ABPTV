---
id: unitary_shimura.standard_weyl
title: The image and all admissible Weyl products
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.compact_ordinary
- unitary_shimura.weyl_products
- unitary_shimura.standard_space
- unitary_shimura.weyl_chambers
- unitary_shimura.adjacent_stages
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.StandardWeyl
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.standard_weyl
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The image and all admissible Weyl products

**Theorem.** Let $`J`$ be a standard Levi subset of a finite reduced crystallographic root system and $`\xi`$ positive outside $`J`$ and zero on $`J`$. Use the relative chambers of the coroots restricted to the Levi parameter space. Suppose the compact families over these chambers and the two stages at each wall satisfy the hypotheses of the several-variable construction. Assume ordinary exponent comparison and the ordinary bound at both ends, with nonzero inducing coinvariants in the chosen nilpotent directions. Then one rational family has nonzero regular values on all increasing intervals. These values factor along every length-additive product with admissible partial products. Between the extreme chambers the value spans the full space of morphisms and realizes the unique irreducible quotient as the least nonzero submodule of the opposite induction.

**Proof.** The normalized relative forms are distinct and all take value one at $`\xi`$. Their regular sign sets are exactly the prescribed chambers. An inducing eigenform produces a nonzero eigenform on the terminal module by evaluation. Apply the several-variable construction to these forms. Inclusions of inversion sets imply inclusions of separating sets, hence the required product formula. The ordinary comparison theorem gives the assertions about the nonzero long value. $`\square`$
