---
id: harish_chandra.recurring_reflection
title: Stability of the recurring slopes under a simple reflection
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_reflection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RecurringReflection
  declarations:
  - Langlands.HarishChandra.Parabolic.MinimalWall.reflect_slope
---

# Stability of the recurring slopes under a simple reflection

**Lemma.** Suppose a simple restricted reflection $`s`$ is realized by the indicated pair of minimal parabolics in a larger Levi. Suppose that for some intercept $`c`$, the weight $`c+zf`$ occurs as an ordinary split weight for uncountably many parameters $`z`$. Then the same assertion holds with slope $`f\circ s`$, for a possibly different intercept.

**Proof.** If $`f=f\circ s`$, retain $`c`$. Otherwise apply the reflection theorem on a transverse line, with new intercept $`c\circ s-r\circ s+r`$, where $`r`$ is the half trace of the chosen minimal radical. $`\square`$
