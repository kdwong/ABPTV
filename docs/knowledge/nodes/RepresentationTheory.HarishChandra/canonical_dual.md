---
id: harish_chandra.canonical_dual
title: The canonical dual realization for the algebraic right adjoint
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_values
- harish_chandra.parabolic_duality
- harish_chandra.parabolic_traces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.CanonicalDual
  declarations:
  - Langlands.HarishChandra.Parabolic.canonical_dual
  - Langlands.HarishChandra.Parabolic.dual_morphism
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The canonical dual realization for the algebraic right adjoint

**Theorem.** Let $`(\mathfrak g,K)`$ and $`(\mathfrak l,H)`$ be
Harish-Chandra pairs with unimodular $`\mathfrak g,\mathfrak k,\mathfrak l`$.
Suppose the parabolic $`j\colon\mathfrak p\hookrightarrow\mathfrak g`$
with split Levi projection $`r`$ has the splitting $`1=ju+\kappa_Ks`$
of the [[node:harish_chandra.parabolic_traces|compact trace theorem]],
with $`uj=1`$ and $`\mathrm{im}s`$ stable under $`\ker(s\kappa_K)`$.
Suppose $`i\colon H\to K`$ is algebraic. In the two conditions for
[[node:harish_chandra.compact_values|compact restriction]], assume the
character $`\nu\circ r`$ and the half trace $`\rho_P`$ vanish separately
on the compact intersection and are separately invariant under $`H`$.

For every admissible algebraic Levi module $`E`$, put
$`X=I_P(E,\nu)`$ and $`Y=I_P(E^\vee,-\nu)`$, both defined by normalized
algebraic induction. There is an isomorphism $`a\colon Y\simeq X^\vee`$
such that the linear form $`y\otimes x\mapsto a(y)(x)`$ agrees on
$`(Y\otimes X)^K`$ with the pairing of the two evaluations at $`1`$.

**Proof.** The two compatibility conditions hold for each normalized
twist, so the compact translates of evaluation give both compact
realizations. The trace computation supplies the hypothesis for
[[node:harish_chandra.parabolic_duality|invariance of the compact average]].
The compact restriction argument gives admissibility of $`X`$. Apply
the duality theorem to these realizations. $`\square`$

**Corollary.** If $`a`$ is this isomorphism, then evaluating $`a^{-1}`$
at the identity gives a morphism from $`X^\vee`$ to the dual inducing
data for the parabolic pair, and its translates separate $`X^\vee`$.

**Proof.** Evaluation on the right adjoint intertwines the parabolic
action and its translates separate $`Y`$. Compose with $`a^{-1}`$. $`\square`$
