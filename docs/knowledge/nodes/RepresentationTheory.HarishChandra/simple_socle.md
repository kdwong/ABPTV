---
id: harish_chandra.simple_socle
title: Finite double duals and the least nonzero submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.weak_integral
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.SimpleSocle
  declarations:
  - Langlands.HarishChandra.finite_double_dual
  - Langlands.HarishChandra.least_of_dual_greatest
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite double duals and the least nonzero submodule

**Proposition.** If $`V`$ is an admissible algebraic $`(\mathfrak g,K)`$-module,
then every element of $`(V^\vee)^\vee`$ is evaluation at a unique vector of
$`V`$. Here $`V^\vee`$ denotes the $`K`$-finite contragredient.

**Proof.** In [[node:harish_chandra.weak_integral|weak representability]]
take $`E=V`$, $`F=V^\vee`$, $`q`$ the evaluation pairing, and $`p`$ the inclusion of
$`(V^\vee)^\vee`$ into $`(V^\vee)^*`$. The common kernel of evaluations on $`F`$
is zero. Representability gives existence, while
[[node:harish_chandra.dual_separation|dual separation]] gives uniqueness.
$`\square`$

**Theorem.** Let $`V`$ be as above. If $`V^\vee`$ has a greatest proper
submodule $`N`$, every simple submodule $`S\subset V`$ is the least nonzero
submodule of $`V`$.

**Proof.** Choose a nonzero functional in $`(V^\vee)^\vee`$ annihilating
$`N`$. By the proposition this functional is evaluation at a nonzero $`v\in V`$.
For every nonzero submodule $`U\subseteq V`$, its annihilator in $`V^\vee`$
is proper and hence contained in $`N`$. Thus $`v\in U`$ by dual separation.
Applying this to $`S`$ and $`U`$ gives $`S\cap U\ne0`$. By simplicity
$`S\subseteq U`$. $`\square`$

**Application.** For opposite induction the hypothesis on $`V^\vee`$ can be
obtained from the image theorem for the dual standard module. This
argument requires no identification of the adjoint of a chosen normalizing
factor.
