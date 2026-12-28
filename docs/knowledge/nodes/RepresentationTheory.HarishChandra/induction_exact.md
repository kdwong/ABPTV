---
id: harish_chandra.induction_exact
title: Exactness of ordinary normalized algebraic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induced_morphisms
- harish_chandra.compact_values
- harish_chandra.compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionExact
  declarations:
  - Langlands.HarishChandra.Parabolic.inducedHom
  - Langlands.HarishChandra.Parabolic.inducedHom_apply
  - Langlands.HarishChandra.Parabolic.inducedHom_surjective
  - Langlands.HarishChandra.Parabolic.induction_exact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Exactness of ordinary normalized algebraic induction

**Definition.** For normalized induction $`I_P(E,\nu)`$ and a morphism
$`f\colon E\to F`$ of $`(\mathfrak l,H)`$-modules, denote by $`I_P(f,\nu)`$
the [[node:harish_chandra.induced_morphisms|induced morphism]] after
inflation and the common twist by $`\nu+\rho_P`$. If $`q_E,q_F`$ denote
evaluation, then $`q_F I_P(f,\nu)=f q_E`$.

**Theorem.** Fix $`\nu`$ and assume the hypotheses of
[[node:harish_chandra.compact_values|the compact realization theorem]]
on the parabolic, the character, and the inclusion of the compact Levi.
Let $`E`$ be a rational pair module for the Levi. Every surjective Levi
morphism $`f\colon E\twoheadrightarrow F`$ induces a surjection. In
particular, every short exact sequence of Levi pair modules gives a
short exact sequence of normalized induced modules.

**Proof.** Complete reducibility of $`E`$ for $`H`$ gives a lift
$`b\colon I_P(F,\nu)\to E`$ of $`q_F`$ through $`f`$, equivariant for $`H`$.
For every $`v\in I_P(F,\nu)`$ the function $`k\mapsto b(kv)`$ is a
[[node:harish_chandra.compact_realization|regular compact section]].
Choose $`x\in I_P(E,\nu)`$ with $`q_E(kx)=b(kv)`$ for every $`k\in K`$.
It follows that

$$
 q_F(k I_P(f,\nu)x)=f(b(kv))=q_F(kv).
$$

Separation by compact translates yields $`I_P(f,\nu)x=v`$. The last
assertion follows by left exactness. $`\square`$
