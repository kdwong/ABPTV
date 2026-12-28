---
id: harish_chandra.graph_accretive
title: Accretivity for the opposite derivatives
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graph_seminorm
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.GraphSeminorm
  declarations:
  - Langlands.HarishChandra.Jacquet.graph_majorant
  - Langlands.HarishChandra.Jacquet.graph_derivative
  - Langlands.HarishChandra.Jacquet.accretive_derivative
  - Langlands.HarishChandra.Jacquet.graph_accretive
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Accretivity for the opposite derivatives

**Lemma.** Let $`A`$ be accretive for $`p`$, meaning $`p(v)\le p(v+tAv)`$ for $`t\ge0`$. If $`B_i A=A B_i+\alpha_i B_i`$ with $`\alpha_i\ge0`$, then

$$
 p(v)\le P(v),\quad p(B_iv)\le P(v),\quad
 (1+t\alpha_i)p(B_iv)\le p(B_i(v+tAv)),\quad
 P(v)\le P(v+tAv).
$$

**Proof.** The first two inequalities follow by nonnegativity. For the third apply accretivity to $`B_iv`$ with parameter $`t/(1+t\alpha_i)`$ and multiply by $`1+t\alpha_i`$. Summing the resulting inequalities gives the last assertion. $`\square`$
