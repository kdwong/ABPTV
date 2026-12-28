---
id: harish_chandra.hermitian_descent
title: Descent of a Hermitian form with prescribed radical
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_duality
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDescent
  declarations:
  - Langlands.HarishChandra.IsInvariantSesquilinear.descent
---

# Descent of a Hermitian form with prescribed radical

**Lemma.** Let $`q:V\to L`$ be a surjective morphism, and let $`H`$ be an invariant Hermitian form on $`V`$. Suppose $`\lbrace v\mid H(v,w)=0\text{ for all }w\rbrace=\ker q`$. Then $`H`$ descends to a unique invariant nondegenerate Hermitian form $`h`$ on $`L`$ satisfying

$$
h(qv,qw)=H(v,w).
$$

**Proof.** The kernel of $`q`$ is also the right radical by Hermitian symmetry. Choose a linear section $`s`$ of $`q`$ and put $`h(x,y)=H(sx,sy)`$. Since $`s(qv)-v\in\ker q`$, the displayed identity follows. Surjectivity now gives uniqueness, both invariance equations and symmetry. If $`x`$ is in the left radical, then $`sx`$ belongs to $`\ker q`$, so $`x=0`$. Symmetry gives right nondegeneracy. $`\square`$
