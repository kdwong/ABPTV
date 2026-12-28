---
id: harish_chandra.jet_precomposition
title: The nilradical acting by precomposition
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_scalars
- harish_chandra.jet_trace
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetPrecomposition
  declarations:
  - Langlands.HarishChandra.Jet.precomposition
  - Langlands.HarishChandra.Jet.precomposition_bracket
  - Langlands.HarishChandra.Jet.precomposition_action
  - Langlands.HarishChandra.Jet.precomposition_space
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The nilradical acting by precomposition

Let $`D,D'`$ be actions of $`\mathfrak u`$ on $`V`$ and $`q:V\to E`$ linear.
Write $`M=D'-D`$. On $`\mathrm{Hom}(V,E)`$ let $`S_X,T_X`$ be
precomposition with $`D_X,M_X`$, respectively.

**Lemma.** Suppose the $`M_X`$ commute and annihilate $`q`$ on the
right. Suppose $`qD_Y M_X=B(Y,X)q`$ and the $`M_X`$ belong to a
subspace preserving the line of $`q`$ on the right and stable under
commutation with $`D_Y`$. Then $`S,T,q,B`$ satisfy the affine action
conditions. Precomposition by the given subspace provides the
invariant scalar multipliers on $`\mathrm{Hom}(V,E)`$.

**Proof.** Precomposition reverses products. Thus $`S`$ and $`S+T`$
are antirepresentations, and $`[T_X,S_Y]`$ is precomposition by
$`[D_Y,M_X]`$. Apply the criterion by multipliers. $`\square`$
