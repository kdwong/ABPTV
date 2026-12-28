---
id: harish_chandra.split_extension_map
title: Complex linear extension of a split map
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.ComplexSplitFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.splitExtension
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Complex linear extension of a split map

**Definition.** For a real linear map $`a:U\to\mathfrak m`$ let $`a_{\mathbb C}:\mathbb C\otimes_{\mathbb R} U\to\mathfrak m`$ be the complex linear extension defined by $`a_{\mathbb C}(z\otimes y)=za(y)`$.
