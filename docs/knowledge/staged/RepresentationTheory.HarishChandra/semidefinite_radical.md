---
id: harish_chandra.semidefinite_radical
title: The radical of a positive semidefinite Hermitian form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.invariant_hermitian_forms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.SemidefiniteRadical
  declarations:
  - Langlands.HarishChandra.zero_diagonal_iff_radical
  - Langlands.HarishChandra.strict_positive_of_semidefinite
---

# The radical of a positive semidefinite Hermitian form

**Lemma.** Let $`H`$ be a Hermitian form on a complex vector space, with $`H(x,x)\ge0`$ for all $`x`$. Then $`H(v,v)=0`$ if and only if $`H(v,w)=0`$ for every $`w`$. In particular a nondegenerate positive semidefinite Hermitian form is positive definite.

**Proof.** Suppose $`H(v,v)=0`$ and $`H(w,v)\ne0`$. Choose $`z`$ such that $`zH(w,v)=-(H(w,w)+1)`$. The value at $`w+zv`$ is then $`-H(w,w)-2<0`$, a contradiction. By symmetry $`v`$ is in the radical. The converse follows on setting $`w=v`$, and the final assertion follows immediately. $`\square`$
