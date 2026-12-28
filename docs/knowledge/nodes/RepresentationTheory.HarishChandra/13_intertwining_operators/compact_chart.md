---
id: unitary_shimura.compact_chart
title: The compact quotient and the open cell measure
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.section_coefficients
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactChart
  declarations:
  - Langlands.RealCoveringGroups.compact_chart
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact quotient and the open cell measure

**Lemma.** Let $`p\colon R\to X`$ be a quotient map of compact
spaces, $`\kappa\colon N\to X`$ continuous and $`dk`$ a finite measure
on $`R`$. Let $`dn`$ be a measure on $`N`$ and $`w`$ a nonnegative
measurable density finite almost everywhere, with

$$
                         p_* dk=\kappa_*(w\thinspace dn).
$$

Use the Borel measurable structures on the targets. Suppose $`Y`$ is
a continuous complex function on $`R`$ constant on the fibres of $`p`$.
Let $`b(n)=w(n)Y(k)`$ whenever $`p(k)=\kappa(n)`$, with this identity
understood away from values where the density is infinite.
Then $`b`$ is integrable and $`\int_R Y(k)\thinspace dk=\int_N b(n)\thinspace dn`$.

**Proof.** Descend $`Y`$ to a continuous function $`F`$ on $`X`$ by the
quotient property. This function is integrable for $`p_* dk`$. Apply
the measure identity and the formula for integration against a
density to $`F`$. $`\square`$
