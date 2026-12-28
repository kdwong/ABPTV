---
id: harish_chandra.split_normalizer
title: The normalizer at a regular element
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_critical
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SplitNormalizer
  declarations:
  - Langlands.HarishChandra.Jacquet.normalizes_of_commuting
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The normalizer at a regular element

**Lemma.** Let $`\mathfrak p`$ be invariant under a compact element
$`k`$ and its inverse. Let $`\mathfrak a\subset\mathfrak p`$ be abelian
and let $`a\in\mathfrak a`$ have centralizer $`\mathfrak a`$ in
$`\mathfrak p`$. If $`y=\mathrm{Ad}(k^{-1})a`$ commutes with $`a`$,
then $`\mathrm{Ad}(k)\mathfrak a\subseteq\mathfrak a`$.

**Proof.** One has $`y\in\mathfrak a`$. For $`z\in\mathfrak a`$,
$`\mathrm{Ad}(k)z`$ belongs to $`\mathfrak p`$ and commutes with
$`\mathrm{Ad}(k)y=a`$. The centralizer condition gives the
inclusion. $`\square`$
