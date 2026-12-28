---
id: unitary_shimura.type_b_long_path_parity
title: Long-row radical of the type B Cartan matrix modulo two
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLongPathParity
  declarations:
  - Langlands.RealCoveringGroups.typeBLongPathSolution_apply
  - Langlands.RealCoveringGroups.natCard_typeBLongPathSolution
  - Langlands.RealCoveringGroups.typeBLongPathSolution_eq_zero_of_last_long
  - Langlands.RealCoveringGroups.typeBCartan_mulVec_mod_two
  - Langlands.RealCoveringGroups.typeBLongPathSolution_iff_long_cartan_rows
  - Langlands.RealCoveringGroups.typeBCartan_mulVec_mod_two_eq_zero_iff
  - Langlands.RealCoveringGroups.natCard_typeBLongCartanKernel
verification:
  alignment: pending
---

# Long-row radical of the type B Cartan matrix modulo two

**Proposition.** Let $`A`$ be the standard Cartan matrix of type $`B_{n+1}`$,
where $`n\geq1`$, ordered with the short simple root last. Reduce $`A`$ over
$`\mathbb F_2`$. The common kernel of the long rows has order four for odd
$`n`$ and order two for even $`n`$. The kernel of all the rows consists of the
vectors supported on the short coordinate.

**Proof.** Write $`x_1,\ldots,x_n`$ for the long coordinates and put
$`x_0=x_{n+1}=0`$. The two entries $`2`$ and $`-2`$ reduce to zero. Each long
row is consequently $`x_{i-1}+x_{i+1}`$ for $`1\leq i\leq n`$. Its vanishing
identifies the two coordinates because the field has characteristic two.
The recurrence gives $`x_i=0`$ for even $`i`$ and $`x_i=x_1`$ for odd $`i`$. The
right boundary forces $`x_1=0`$ when $`n`$ is even. The short coordinate is
free in both cases. The short row is $`x_n`$, so requiring it to vanish
forces every long coordinate to vanish. $`\square`$
