---
id: unitary_shimura.restricted_simple_expansion
title: Positive restriction and real root values on split directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.coroot_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedSimpleExpansion
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.positive_expansion
  - Langlands.RealCoveringGroups.StandardIntegral.restricted_expansion
  - Langlands.RealCoveringGroups.StandardIntegral.real_root_values
---

# Positive restriction and real root values on split directions

**Lemma.** Let $`\Delta`$ be a simple system of a reduced
crystallographic real root system in $`X`$. Write $`Z(y)`$ for
split directions indexed by $`y\in X^*`$ in a complex
Cartan subalgebra. Suppose every simple complex root $`\beta`$
vanishes on these directions or satisfies
$`\beta(Z(y))=a\thinspace y(\alpha)`$ for a positive restricted root
$`\alpha`$ and a nonnegative real number $`a`$. Then there exist
$`c_{\beta i}\ge0`$ such that

$$
 \beta(Z(y))=\sum_{i\in\Delta} c_{\beta i}\thinspace y(\alpha_i).
$$

All complex roots take real values on the real split directions.

**Proof.** For a simple restricted root the desired expansion
has coefficients given by a column of the identity matrix.
Every nonsimple positive root is a simple root plus a positive
root of smaller height. Add their expansions and use induction
on height. Multiplication by $`a`$ preserves nonnegativity. A
vanishing restriction has all coefficients zero. The same
induction on the complex roots proves reality for all positive
roots. Negation gives the result for negative roots. $`\square`$
