---
id: harish_chandra.jet_trace
title: The trace shift for a Levi element
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_moment
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetTrace
  declarations:
  - Langlands.HarishChandra.Jet.IsAffineAction.trace_shift
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The trace shift for a Levi element

Let $`\mathfrak u`$ be finite dimensional and unimodular, so
$`\mathrm{tr}(\mathrm{ad}X)=0`$ for all $`X`$.
Assume the criterion by scalar multipliers, and choose dual
families for $`B`$. For a derivation $`y`$ of $`\mathfrak u`$
let $`S^0=S`$, $`S^1=S+T`$ and suppose $`R^0,R^1`$ satisfy

$$
 R^j q=0,\qquad R^j S^j_X=S^j_X R^j-S^j_{yX}.
$$

**Theorem.** For the formal solution $`q_n`$ one has

$$
 R^0 q_n+(R^1-R^0)q_{n+1}=\mathrm{tr}(y)q_n .
$$

**Proof.** Write $`(q_n,b_n)`$ for the extended solution. It belongs
to the derivative filtration for either action. Hence for each
$`j=0,1`$ we have $`R^j q_n+\sum_i S^j_{d_i} b_n(d^i)=0`$.
Subtract the two equations at $`n+1`$. Now

$$
 T_{d_i} b_{n+1}(d^i)=-S_{d_i} b_n(d^i)-d^i(y d_i)q_n+
 b_n(d^i\circ\mathrm{ad}d_i).
$$

Sum over $`i`$. The last sum vanishes by unimodularity, and the
middle sum is $`-\mathrm{tr}(y)q_n`$. Substitution of the
equation for $`j=0`$ at $`n`$ proves the formula. $`\square`$
