---
id: harish_chandra.power_morphism
title: Functoriality of nilradical powers and comparison of images
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_power
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.PowerMorphism
  declarations:
  - Langlands.HarishChandra.Jacquet.map_power_le
  - Langlands.HarishChandra.Jacquet.truncated_image_le
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Functoriality of nilradical powers and comparison of images

**Lemma.** Let $`q:V\to W`$ intertwine the Lie actions.
For any set $`R\subseteq\mathfrak g`$ one has
$`q(R^dV)\subseteq R^dW`$. Let $`U,C\subset V`$ be subspaces
with $`q(C)=0`$. If the image of $`U`$ in $`V/R^dV`$ is contained
in that of $`C`$, then $`q(U)\subseteq R^dW`$.

**Proof.** The first assertion follows by induction on the
degree using $`q(Xv)=Xq(v)`$. For $`v\in U`$ choose $`w\in C`$
with $`v-w\in R^d V`$. Then $`q(v)=q(v-w)\in R^d W`$.
$`\square`$
