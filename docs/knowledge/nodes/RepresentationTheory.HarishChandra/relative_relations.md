---
id: harish_chandra.relative_relations
title: Transport of relative equations to the inverse image of a Levi power
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.preimage_powers
- harish_chandra.normalize_extension
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeRelations
  declarations:
  - Langlands.HarishChandra.Jacquet.relative_relation
  - Langlands.HarishChandra.Jacquet.relative_radical
  - Langlands.HarishChandra.Jacquet.relative_next
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Transport of relative equations to the inverse image of a Levi power

**Lemma.** Let $`U=\ker q`$ and $`L_j=N^j V`$ for a family of
nilpotent directions $`N`$. Suppose $`g|_U=f|_U`$ and
$`g(L_{j+1})=0`$. If $`A`$ preserves $`U`$ and $`L_{j+1}`$ and
$`f(Av)=c f(v)`$ for $`v\in U`$, then $`g(Av)=c g(v)`$ for
$`v\in U+L_{j+1}`$. If $`A V\subseteq U`$ and $`fA=0`$, then
$`gA=0`$. If $`A\in N`$, $`A U\subseteq U`$ and $`f(AU)=0`$, then
$`g(A(U+L_j))=0`$.

**Proof.** On $`U`$ use agreement of the forms and stability.
On the power use respectively $`A L_{j+1}\subseteq L_{j+1}`$
and $`A L_j\subseteq L_{j+1}`$. The assertion for $`AV\subseteq U`$
follows from agreement on the entire image. $`\square`$
