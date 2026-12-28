---
id: harish_chandra.central_monoform
title: Morphisms from submodules under a common scalar twist
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_action
- harish_chandra.monoform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralMonoform
  declarations:
  - Langlands.HarishChandra.central_vanishing
  - Langlands.HarishChandra.central_monoform
---

# Morphisms from submodules under a common scalar twist

**Proposition.** Let $`r:\mathfrak g_1\to\mathfrak g`$ be a surjection and let $`c`$ be a character of $`\mathfrak g_1`$. Replace each action $`\sigma`$ by $`\sigma r+c\thinspace1`$. If every morphism from a proper submodule of $`V`$ to $`W`$ vanishes, then the same holds for the new actions. If $`W`$ is monoform, then its new action is monoform.

**Proof.** The submodules are unchanged under this operation. Every morphism on a submodule for the new actions commutes with the original Lie algebra actions, by subtracting $`c(X)`$ on the two sides and using surjectivity of $`r`$. Its underlying linear map is unchanged. Thus vanishing and injectivity of nonzero morphisms are preserved. $`\square`$
