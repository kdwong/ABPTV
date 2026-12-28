---
id: harish_chandra.transpose_weight
title: The sign of the grading on the contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.average_transpose
- harish_chandra.relative_lower_ray
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.TransposeWeight
  declarations:
  - Langlands.HarishChandra.Jacquet.transpose_weight
  - Langlands.HarishChandra.Jacquet.transpose_stability
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The sign of the grading on the contragredient

**Lemma.** Let $`j:Y\to V^*`$ be an injective linear map and suppose $`j((C-\chi)y)=j(y)A`$ and $`j(Ty)=-j(y)B`$. If $`BA=(A+\alpha)B`$, then $`[C,T]=\alpha T`$. If the image of a map $`\ell:\mathcal A\to V^*`$ is stable under precomposition by $`A`$ and $`B`$, then $`j^{-1}(\mathrm{im}\ell)`$ is stable under $`C`$ and $`T`$.

**Proof.** The two terms involving $`\chi`$ cancel on applying $`j`$ to the commutator. Its value at $`v`$ becomes $`-j(y)((BA-AB)v)=\alpha j(Ty)(v)`$. The second assertion follows by closure under scalar multiples and sums. $`\square`$
