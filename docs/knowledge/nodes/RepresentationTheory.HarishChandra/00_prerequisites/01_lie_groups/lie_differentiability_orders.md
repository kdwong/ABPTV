---
id: unitary_shimura.lie_differentiability_orders
title: Differentiability orders for Lie differentiation
kind: proposition
status: formalized
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses: []
verification:
  alignment: pending
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieRegularity
  declarations:
  - Langlands.RealCoveringGroups.finiteLieDerivativeOrder
---

# Differentiability orders for Lie differentiation

**Proposition.** Let $`k`$ be a real or complex normed field, let $`E`$ be a normed $`k`$-vector space, and let $`G`$ be a smooth Lie group with manifold structure given by $`E`$. The group $`G`$ has the differentiability required to form its Lie algebra. In particular, the differentiability order required for Lie differentiation of order three is finite and is bounded by smooth order.

**Proof.** Over a real or complex normed field, the minimum differentiability order appearing in the Lie derivative agrees with the specified admissible finite order. This order is at most smooth order. Restricting the differentiability of the multiplication and inverse maps supplies the asserted Lie group structure. This completes the proof.

The restriction of the Lie group differentiability order uses the existing Mathlib theorem `LieGroup.of_le`.
