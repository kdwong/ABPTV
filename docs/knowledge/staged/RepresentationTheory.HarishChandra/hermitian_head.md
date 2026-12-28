---
id: harish_chandra.hermitian_head
title: The normalized long form on the head of an algebraic pair module
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.long_hermitian_form
- harish_chandra.radical_socle
- harish_chandra.pair_actions
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianHead
  declarations:
  - Langlands.HarishChandra.GK.hermitian_head
---

# The normalized long form on the head of an algebraic pair module

**Proposition.** Let $`I,O`$ be algebraic pair modules for the complexification of a real Lie algebra with Zariski dense compact real form. Let $`D:O\to I^\vee`$ be a Hermitian duality. Suppose $`T:I\to O`$ is nonzero, spans the space of morphisms and has kernel $`\mathrm{rad}(I)`$. Put $`B(v,w)=(D(Tv))(w)`$. There exists $`u`$ with $`B(u,u)\ne0`$. For every such $`u`$, the form $`H=B/B(u,u)`$ is invariant Hermitian and spans all invariant sesquilinear forms. Its radical is $`\ker T`$. The form $`H`$ induces a unique nondegenerate invariant Hermitian form on the head $`I/\mathrm{rad}(I)`$. The head is unitarizable if and only if $`H(v,v)\ge0`$ for all $`v`$.

**Proof.** The natural map onto the head is surjective and its kernel equals $`\ker T`$. Regard the simultaneous intertwining maps as maps for the compact and infinitesimal actions. Apply the long form theorem to the natural projection. $`\square`$
