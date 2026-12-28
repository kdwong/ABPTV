---
id: harish_chandra.compact_defect
title: Detecting infinitesimal equivariance at evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactDefect
  declarations:
  - Langlands.HarishChandra.compact_differential_map
  - Langlands.HarishChandra.vanishing_of_compact_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Detecting infinitesimal equivariance at evaluation

Let $`p:W\to E`$ be an evaluation whose compact translates
separate points. Suppose $`\mathfrak g=\mathfrak p+\mathfrak k`$.

**Lemma.** A compact equivariant linear map of algebraic pair
modules commutes with their compact differentials. If a linear
map $`D:\mathfrak g\to\mathrm{Hom}(V,W)`$ is compact
equivariant, vanishes on $`\mathfrak k`$ and has $`p D(Y)=0`$
for every $`Y\in\mathfrak p`$, then $`D=0`$.

**Proof.** Differentiate the equality of compact matrix coefficients
using the algebraic tangent vectors. For the second assertion
$`pD`$ vanishes by the infinitesimal sum. Applying this at
$`\mathrm{Ad}(k)X`$ and $`kv`$ gives $`p(k D(X)v)=0`$
for all $`k`$. Separation proves the result. $`\square`$
