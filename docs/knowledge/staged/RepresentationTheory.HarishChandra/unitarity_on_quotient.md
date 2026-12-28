---
id: harish_chandra.unitarity_on_quotient
title: The sign of an invariant form on a quotient
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_descent
- harish_chandra.semidefinite_radical
- unitary_shimura.invariant_hermitian_forms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.UnitarityOnQuotient
  declarations:
  - Langlands.HarishChandra.unitarity_on_quotient
---

# The sign of an invariant form on a quotient

**Proposition.** Let $`q:V\to L`$ be a surjective morphism of complexified pair modules. Let $`H`$ be an invariant Hermitian form with $`H(u,u)=1`$ such that every invariant sesquilinear form $`A`$ on $`V`$ equals $`A(u,u)H`$. Let $`h`$ be an invariant nondegenerate Hermitian form on $`L`$ with $`h(qv,qw)=H(v,w)`$. Then $`L`$ is unitarizable for the given real forms if and only if $`H`$ is positive semidefinite.

**Proof.** If $`L`$ is unitarizable, pull a positive invariant form on $`L`$ back to $`V`$. Its value at $`u`$ is strictly positive because $`h(qu,qu)=1`$. Thus the pullback is a positive real multiple of $`H`$, and $`H`$ is positive semidefinite. In the converse direction, surjectivity gives positive semidefiniteness of $`h`$, and nondegeneracy gives positive definiteness by the preceding lemma. $`\square`$
