---
id: unitary_shimura.localized_standard_modules
title: Standard operators from the localized Bruhat filtration and an Iwasawa decomposition
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.nonzero_coinvariants
- unitary_shimura.cell_nonvanishing
- unitary_shimura.cell_expansion
- unitary_shimura.dualizing_standard_modules
- harish_chandra.osborne_iwasawa
- harish_chandra.evaluation_coinvariants
- harish_chandra.dual_admissible
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LocalizedStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.localized_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Standard operators from the localized Bruhat filtration and an Iwasawa decomposition

**Theorem.** Let $`E`$ be irreducible admissible Levi data, with real central exponent zero on the grading direction, and let the real part of the inducing parameter be positive off the Levi. Use the parabolic splittings, root multiplicities, relative chambers, affine characters, wall stages, and dualizing automorphism of the theorem on duality and Weyl products. Suppose that the initial inductions $`I=I_P(E,\nu)`$ and $`D=I_P(E^\vee,-\nu)`$ are finitely generated over $`U(\mathfrak g)`$. Take an infinitesimal Iwasawa decomposition as in Osborne's lemma for the minimal nilradical of $`D`$. Assume that the minimal nilradical is spanned by $`X`$ with $`X+Y\in\mathfrak k`$, $`[H,X]=nX`$, $`[H,Y]=-nY`$ for some $`Y`$ and positive integer $`n`$ with a single grading element $`H`$. Suppose that the ordinary minimal Levi coinvariants of $`E^\vee`$ satisfy the tempered exponent inequalities, and that the localized cell filtration holds for the full minimal torsion dual of $`D`$.

Then a common rational normalization of the compact intertwiners has nonzero regular values on the increasing intervals at the given parameter. Their products agree with the value of every admissible length-additive Weyl factorization. The long operator spans the entire space of morphisms from $`I`$ to $`I_{\bar P}(E,\nu)`$. Its image is the least nonzero submodule of the target and is an irreducible Harish-Chandra module. Its kernel contains every proper submodule of $`I`$. Each surjection of $`I`$ onto a simple module induces a unique isomorphism from that module to the image compatible with the long operator.

**Proof.** Compact reciprocity gives admissibility of $`D`$ from admissibility of $`E^\vee`$. Hence Osborne's lemma gives finite generation of $`D`$ over the enveloping algebra of the minimal nilradical. Evaluation is onto the nonzero $`E^\vee`$. The polynomial moment argument for the good filtration of $`D`$ shows that $`D/\mathfrak uD\ne0`$. The localized cell filtration implies nonvanishing of the minimal Levi coinvariants, and evaluation gives their finiteness. The Levi action preserves the evaluation kernel. Apply the cell expansion theorem, followed by the theorem on duality and Weyl products. $`\square`$
