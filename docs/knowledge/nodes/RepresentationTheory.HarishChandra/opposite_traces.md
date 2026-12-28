---
id: harish_chandra.opposite_traces
title: Opposite parabolic half traces on the common Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_traces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeTraces
  declarations:
  - Langlands.HarishChandra.Parabolic.halfTrace_opposite
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite parabolic half traces on the common Levi

**Proposition.** Let $`\mathfrak g`$ and $`\mathfrak l`$ be finite-dimensional
unimodular Lie algebras. Let $`\mathfrak p,\mathfrak q`$ have Levi
projections $`r,r'`$ and inclusions $`j,j'`$ into $`\mathfrak g`$.
Suppose the Levi sections $`t,t'`$ satisfy $`jt=j't'`$ and the sum
$`\mathfrak p\oplus\ker r'\to\mathfrak g`$ via $`j`$ and $`j'`$ is a
linear isomorphism. Then

$$
 \rho_Q(t'Z)=-\rho_P(tZ)\qquad (Z\in\mathfrak l).
$$

**Proof.** Both summands are invariant under $`\mathrm{ad}(jtZ)`$.
The first contributes $`2\rho_P(tZ)`$ to the trace by the
[[node:harish_chandra.parabolic_traces|parabolic trace formula]].
The second contributes $`2\rho_Q(t'Z)`$ by the definition of the half
trace. The sum vanishes by unimodularity of $`\mathfrak g`$. $`\square`$
