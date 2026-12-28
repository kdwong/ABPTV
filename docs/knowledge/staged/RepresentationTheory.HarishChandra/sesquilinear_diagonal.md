---
id: harish_chandra.sesquilinear_diagonal
title: Determination of a sesquilinear form by its diagonal
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hermitian_duality
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.SesquilinearDiagonal
  declarations:
  - Langlands.HarishChandra.nonzero_diagonal
  - Langlands.HarishChandra.IsInvariantSesquilinear.adjoint
  - Langlands.HarishChandra.IsInvariantSesquilinear.smul
---

# Determination of a sesquilinear form by its diagonal

**Lemma.** A nonzero conjugate-first sesquilinear form $`B`$ on a complex vector space has $`B(v,v)\ne0`$ for some vector $`v`$. If $`B`$ is invariant under a group action and real infinitesimal actions, then $`B^*(v,w)=\overline{B(w,v)}`$ and $`cB`$ are invariant for every $`c\in\mathbb C`$.

**Proof.** If the diagonal vanishes, substitution of $`v+w`$ and $`v+iw`$ gives $`B(v,w)+B(w,v)=0`$ and $`i(B(v,w)-B(w,v))=0`$. Thus $`B=0`$. Conjugating each invariance equation with the two arguments exchanged gives the equation for $`B^*`$. Each equation is linear in the form. $`\square`$
