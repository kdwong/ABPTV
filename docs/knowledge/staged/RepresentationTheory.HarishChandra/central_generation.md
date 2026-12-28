---
id: harish_chandra.central_generation
title: Finite generation under a scalar twist of a surjective pullback
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_action
- harish_chandra.lie_generation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralGeneration
  declarations:
  - Langlands.HarishChandra.central_generation_iff
---

# Finite generation under a scalar twist of a surjective pullback

**Proposition.** Let $`r:\mathfrak g_1\to\mathfrak g`$ be a surjective Lie homomorphism and $`c`$ a Lie character of $`\mathfrak g_1`$. A module $`V`$ with action $`\sigma`$ is finitely generated over $`U(\mathfrak g)`$ if and only if it is finitely generated over $`U(\mathfrak g_1)`$ for $`\sigma r+c\thinspace1_V`$.

**Proof.** A complex subspace is stable under $`\sigma r+c\thinspace1_V`$ if and only if it is stable under $`\sigma r`$. By surjectivity this is equivalent to stability under $`\sigma`$. The finite generating sets therefore coincide. $`\square`$
