---
id: harish_chandra.linear_weights
title: Linearity of the two coefficients of a recurring affine weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LinearWeights
  declarations:
  - Langlands.HarishChandra.Jacquet.IsOrdinaryWeight.extend
  - Langlands.HarishChandra.Jacquet.linear_weights
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Linearity of the two coefficients of a recurring affine weight

**Lemma.** Let $`Z:I\to\mathfrak g`$ be any family. Every ordinary weight for the elements $`Z_y`$ is the restriction of a linear form on $`\mathfrak g`$. If $`c+zb`$ occurs for uncountably many parameters, both $`c`$ and $`b`$ are restrictions of linear forms on $`\mathfrak g`$.

**Proof.** Given a nonzero eigenform $`f`$, choose $`v`$ with $`f(v)\ne0`$. The linear form $`X\mapsto f(Xv)/f(v)`$ restricts to the ordinary weight. For the second assertion take the difference quotient at two distinct parameters to recover $`b`$, then subtract the corresponding multiple of $`b`$ to recover $`c`$. $`\square`$
