---
id: harish_chandra.minimal_split_dual
title: Every functional on the minimal split summand is a Killing functional
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.minimal_split_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalSplitDual
  declarations:
  - Langlands.HarishChandra.Parabolic.minimal_split_dual
---

# Every functional on the minimal split summand is a Killing functional

**Lemma.** Let $`\mathfrak a=\mathrm{span}_{\mathbb C}\lbrace Y_y\rbrace`$ be a split summand on which $`\kappa_G`$ is nondegenerate. For each linear functional $`f`$ on the minimal Levi there exists $`z\in\mathfrak a`$ such that $`\kappa_G(z,Y_y)=f(Y_y)`$ for every $`y`$.

**Proof.** The map $`\mathfrak a\to\mathfrak a^*`$ defined by the Killing form is injective, hence surjective by finite dimensionality. Apply this to the restriction of $`f`$. $`\square`$
