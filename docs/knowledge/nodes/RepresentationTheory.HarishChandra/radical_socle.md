---
id: harish_chandra.radical_socle
title: The radical, head and socle of a pair module
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.RadicalSocle
  declarations:
  - Langlands.HarishChandra.GK.radical
  - Langlands.HarishChandra.GK.head
  - Langlands.HarishChandra.GK.socle
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# The radical, head and socle of a pair module

**Definition.** Let $X$ be an algebraic $(\mathfrak g,K)$-module.
Define
$$
 \operatorname{rad}X=\bigcap_{B\text{ maximal proper in }X} B,
 \qquad \operatorname{hd}X=X/\operatorname{rad}X,\qquad
 \operatorname{soc}X=\sum_{C\text{ minimal nonzero in }X} C.
$$
Maximality and minimality refer to simultaneous submodules. The
intersection of the empty family is $X$, and its sum is zero.
Intersections and sums are stable since each constituent is
stable. The projection onto the head and inclusion of the socle
are the quotient and inclusion of the algebraic pair category.
