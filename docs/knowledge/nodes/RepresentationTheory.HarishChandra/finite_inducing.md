---
id: harish_chandra.finite_inducing
title: Finite generation descends through parabolic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_restriction
- harish_chandra.lie_generation
- harish_chandra.compact_induced_map
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.FiniteInducing
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.finite_inducing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation descends through parabolic induction

**Proposition.** Let $`I_P^G(E,\nu)`$ be realized by compact sections with the parabolic evaluation relations and $`\mathfrak g=\mathfrak p+\mathfrak k`$. If the induction is finitely generated as a $`U(\mathfrak g)`$-module, then $`E`$ is finitely generated as a $`U(\mathfrak l)`$-module. The inducing module may be reducible.

**Proof.** Enlarge a finite generating set to its finite-dimensional compact span $`F`$. Suppose $`L\subseteq E`$ is an $`\mathfrak l`$-submodule containing the evaluation of $`F`$. For the composite $`q`$ of evaluation with $`E\to E/L`$, let $`D`$ consist of those $`v`$ with $`q(kv)=0`$ for all $`k\in K`$. Differentiation of these identities gives $`q(Zv)=0`$ for $`Z\in\mathfrak k`$. For $`Y\in\mathfrak p`$, $`q(Yv)=0`$ follows from stability of $`L`$ under the normalized parabolic action. Applying the two statements to $`kv`$ and decomposing $`\mathrm{Ad}(k)X`$ gives $`Xv\in D`$ for all $`X\in\mathfrak g`$. As $`F\subseteq D`$, this implies $`D`$ is the entire induction. Surjectivity of evaluation gives $`L=E`$. A basis of the image of $`F`$ is therefore a finite set of generators. $`\square`$
