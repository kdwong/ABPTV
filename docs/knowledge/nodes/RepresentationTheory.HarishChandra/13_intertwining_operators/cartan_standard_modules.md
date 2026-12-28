---
id: unitary_shimura.cartan_standard_modules
title: The long image and exact Weyl products for tempered standard modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.tempered_head
- unitary_shimura.monoform_standard_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CartanStandardModules
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.cartan_standard_modules
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The long image and exact Weyl products for tempered standard modules

Let $`I_P(E,\nu)`$ be normalized induction of an irreducible admissible Levi module with strictly positive real parameter off its Levi roots. Assume the ordinary tempered criterion for $`E^\vee`$, the compact and root hypotheses of the Langlands quotient theorem, the dualizing hypotheses for the pair and inducing module, and the coherent character and wall stage hypotheses for the relative chambers.

**Theorem.** There is a common rational normalization regular and nonzero on increasing chamber intervals at $`\nu`$. For every length-additive product $`w_n=v_{n-1}\cdots v_0`$ with $`w_0=1`$ and $`w_{j+1}=v_jw_j`$ transporting the simple Levi roots to simple roots, the standard operator is the ordered composite of the operators for its steps. The operator between opposite parabolics has greatest proper kernel and least nonzero image. Its image is irreducible, is a Harish-Chandra module and identifies over the source with every irreducible quotient. Every morphism between the two endpoint modules is a unique scalar multiple of the long operator.

**Proof.** The Langlands quotient theorem gives algebraic generation of both the standard module and its restricted dual, and monoformness of the latter. Apply the dualizing transport theorem and the theorem on coherent standard operators with monoform dual. All proper submodules lie in the kernel of the endpoint operator. The universal identification is the first isomorphism theorem. $`\square`$
