---
id: harish_chandra.evaluation_surjective
title: Prescribing the value of a regular compact section
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_action
- harish_chandra.regular_functions
- harish_chandra.dual_separation
- harish_chandra.compact_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.EvaluationSurjective
  declarations:
  - Langlands.HarishChandra.Parabolic.extend_orbit
  - Langlands.HarishChandra.Parabolic.section_at_identity
  - Langlands.HarishChandra.Parabolic.evaluation_surjective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Prescribing the value of a regular compact section

**Lemma.** Suppose that $`i\colon H\to K`$ is a homomorphism of complex
affine groups such that restriction $`\mathbb C[K]\to\mathbb C[H]`$ is
surjective. Let $`E`$ be any rational $`H`$-module. For each $`v\in E`$
there exists a [[node:harish_chandra.regular_functions|regular function]]
$`f\colon K\to E`$ with $`f(i(h))=hv`$ for every $`h\in H`$.

**Proof.** The span of $`Hv`$ is finite dimensional. Choose a basis and
extend each of the regular coordinate functions of the orbit map.
$`\square`$

**Theorem.** If $`H`$ is also reductive, there exists such a function
satisfying $`f(i(h)k)=hf(k)`$ for every $`h\in H`$ and $`k\in K`$.
Consequently evaluation at the identity is surjective for normalized
algebraic induction under the hypotheses on the compact realization
in [[node:harish_chandra.compact_values|compact restriction]].

**Proof.** Write $`R`$ for the rational representation of $`K`$ by right
translations on regular $`E`$-valued functions. Its restriction to $`H`$
is rational. The functions $`u`$ satisfying $`u(i(h))=hu(1)`$ for every
$`h\in H`$ form an $`H`$-submodule $`U`$, on which evaluation is equivariant.
By [[node:harish_chandra.dual_separation|complete reducibility]], extend
evaluation to an $`H`$-map $`p\colon R\to E`$. For $`u`$ obtained in the
lemma we have $`u\in U`$ and $`u(1)=v`$. Thus $`k\mapsto p(R(k)u)`$ is the
required section. The last assertion follows from the realization of
all regular sections by vectors of the induced module. $`\square`$
