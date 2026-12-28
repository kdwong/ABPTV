---
id: unitary_shimura.algebraic_factorization
title: The algebraic long product and its irreducible image
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.algebraic_product
- unitary_shimura.chamber_normalization
- unitary_shimura.parabolic_blocks
- unitary_shimura.adjacent_pullback
- harish_chandra.induced_specialization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AlgebraicFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.algebraic_factorization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The algebraic long product and its irreducible image

**Theorem.** Fix opposite normalized parabolic inductions $`V=I_P(E,\nu)`$ and $`W=I_{\bar P}(E,\nu)`$ with the hypotheses on the Levi module, the grading, ordinary exponents, inducing coinvariants and restricted pairings of [[node:harish_chandra.algebraic_product|the algebraic image theorem]]. Use its nilradical and ordinary transpose weight. Consider a full finite real hyperplane arrangement indexing a family of algebraic pair modules for the same ambient pair. At $`x`$ identify the initial and opposite members with $`V`$ and $`W`$. Assume the compact actions are fixed, rational and admissible, and that all the families are simple on a set of parameters whose Zariski closure contains $`x`$. For each increasing adjacent pair assume there exists a regular specialization inducing an injection by pullback on the indicated ordinary eigenforms.

There is a simultaneous choice of nonzero regular specializations $`B_{ji}`$ on all increasing intervals with the following properties.

1. Every regular specialization on the interval is a unique scalar multiple of $`B_{ji}`$.
2. For every increasing string, the direct operator equals the ordered composition, with the empty product equal to the identity.
3. The direct operator from the initial to the opposite chamber, transported to $`V\to W`$, has greatest proper kernel, simple image and spans the entire morphism space with unique scalar coefficients.

In particular, the second assertion applies to the length-additive products of [[node:unitary_shimura.parabolic_blocks|the block factorization theorem]].

**Proof.** The eigenform at the opposite parabolic obtained by evaluation pulls back to a nonzero eigenform in the chosen realization. Apply [[node:unitary_shimura.chamber_normalization|the normalization theorem]] for all intervals. Its triple identity gives the product formula by induction. The pullback of the direct map is injective on the ordinary eigenforms, so the algebraic image theorem applies. $`\square`$

**Remark.** The hypotheses on the adjacent operators have distinct justifications. [[node:unitary_shimura.adjacent_pullback|The two Bruhat filtrations]] imply injectivity. [[node:harish_chandra.induced_specialization|Induction in the compact realization]] preserves regular specialization.
