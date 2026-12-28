---
id: harish_chandra.parabolic_duality
title: Duality for normalized algebraic parabolic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_pairing
- harish_chandra.invariant_pairing
- harish_chandra.parabolic_traces
- harish_chandra.trace_invariance
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.ParabolicDuality
  declarations:
  - Langlands.HarishChandra.Parabolic.dual_trace
  - Langlands.HarishChandra.Parabolic.normalized_pairing
  - Langlands.HarishChandra.Parabolic.induced_dual
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Duality for normalized algebraic parabolic induction

**Notation.** Let $`E`$ be an admissible algebraic Levi module with
compact group $`H`$. For the same parabolic and its Levi projection $`r`$,
take inducing data $`(E,\nu)`$ and $`(E^\vee,-\nu)`$. Let $`X,Y`$ be
algebraic realizations with the corresponding evaluation maps $`p,p'`$,
respectively. Each evaluation is equivariant for $`H`$ and for
$`\mathfrak p`$ with its normalized action. Assume $`H\to K`$ is algebraic,
the compact restriction maps give bijections with the spaces of regular
compact sections, and the splitting and trace identity of
[[node:harish_chandra.trace_invariance|infinitesimal invariance]] hold
for $`\chi=2\rho_P`$. The latter identity follows, for instance, under
the hypotheses of [[node:harish_chandra.parabolic_traces|the compact
trace theorem]].

**Lemma.** For $`A\in\mathfrak p`$, $`x\in E`$ and $`f\in E^\vee`$ the
two normalized actions $`d_\nu`$ and $`d^\vee_{-\nu}`$ satisfy

$$
 (d^\vee_{-\nu}(A)f)(x)+f(d_\nu(A)x)=2\rho_P(A) f(x).
$$

**Proof.** The Levi differential and its negative transpose cancel.
The two characters sum to $`2\rho_P`$. $`\square`$

**Theorem.** The compact average of $`Q(y\otimes x)=(p'y)(px)`$ is
nondegenerate and invariant under $`(\mathfrak g,K)`$. It identifies
$`Y`$ with $`X^\vee`$.

**Proof.** The tensor product $`Y\otimes X`$ is an algebraic pair module.
Its compact representation is semisimple, hence $`Q`$ has a unique
invariant average. Its nondegeneracy is the
[[node:harish_chandra.compact_pairing|compact pairing theorem]].
The lemma and parabolic covariance give the character $`2\rho_P`$ for
$`Q`$ under the diagonal parabolic action. Thus the compact average kills
the diagonal Lie action by the trace identity. The resulting bilinear
pairing is invariant. For admissible $`X`$, the
[[node:harish_chandra.invariant_pairing|invariant pairing theorem]]
identifies $`Y`$ with $`X^\vee`$. Admissibility of normalized induction
follows from the compact restriction theorem. $`\square`$
