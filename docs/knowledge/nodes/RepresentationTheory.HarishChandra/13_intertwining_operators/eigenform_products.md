---
id: unitary_shimura.eigenform_products
title: Nonvanishing of parabolic and Weyl products
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.jacquet_pullback
- unitary_shimura.parabolic_strings
- unitary_shimura.standard_factorization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.EigenformProducts
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.string_injective
  - Langlands.RealCoveringGroups.StandardIntegral.string_ne_zero
  - Langlands.RealCoveringGroups.StandardIntegral.word_injective
  - Langlands.RealCoveringGroups.StandardIntegral.word_ne_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonvanishing of parabolic and Weyl products

**Theorem.** Fix a monoid $`\Gamma`$ and ordinary eigenforms $`D_{\chi,N}`$ for a single choice of $`N\subseteq\Gamma`$, $`a\in\Gamma`$ and $`\chi\in\mathbb C`$ throughout a family of complex representations of $`\Gamma`$.

1. Consider a finite string $`P_0,\ldots,P_n`$ with arrows $`A_{P_{i+1}|P_i}`$. If every arrow induces an injection by pullback on $`D_{\chi,N}`$, so does the ordered product. If $`D_{\chi,N}(V_{P_n})\ne0`$, the product is nonzero.
2. Let $`W`$ be the Weyl group of a reduced crystallographic root system with base $`\Delta`$. Associate arrows $`A_{s_iw|w}`$ to the simple left ascents $`w\mapsto s_iw`$. If each induces an injection by pullback, the same conclusions hold for every reduced expression, including the empty expression, with the indicated terminal module.

**Proof.** The empty product induces the identity. In the first assertion use [[node:harish_chandra.jacquet_pullback|composition of pullbacks]] and induction on $`n`$. For the second, deleting the first letter leaves a reduced expression, and that letter gives a simple left ascent from its product. Induction on the length therefore applies again. A zero operator cannot induce an injection from a nonzero space. $`\square`$
