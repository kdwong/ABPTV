---
id: harish_chandra.jet_multipliers
title: The criterion by invariant scalar multipliers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetMultipliers
  declarations:
  - Langlands.HarishChandra.Jet.IsAffineAction.of_multipliers
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The criterion by invariant scalar multipliers

**Lemma.** Suppose $`S,S+T`$ are antirepresentations, the $`T_X`$
commute and kill $`q`$, and $`T_XS_Yq=B(Y,X)q`$. Suppose the $`T_X`$
belong to a subspace $`R`$ of endomorphisms preserving the line
$`\mathbb C q`$ and stable under commutation with the $`S_Y`$.
Then $`S,T,q,B`$ satisfy the affine action conditions.

**Proof.** Apply the filtration lemma to $`T_X`$ with scalar $`0`$
and to $`[T_X,S_Y]`$ with scalar $`B(Y,X)`$. $`\square`$
