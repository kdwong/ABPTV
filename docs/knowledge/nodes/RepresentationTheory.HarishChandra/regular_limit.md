---
id: harish_chandra.regular_limit
title: Limits of regular coefficients on a complex line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_along
- harish_chandra.regular_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularLimit
  declarations:
  - Langlands.HarishChandra.HasRegularValue.tendsto_along
  - Langlands.HarishChandra.IsGenericAlong.cluster
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Limits of regular coefficients on a complex line

**Lemma.** If $`f`$ has regular value $`a`$ at $`x`$ on a set $`S`$ in the character space, then $`f(x+tu)\to a`$ as $`t\to0`$ subject to $`x+tu\in S`$. If $`S`$ is generic along $`u`$, then $`0`$ belongs to the closure of the set of these $`t`$.

**Proof.** On the indicated line write $`d f=b`$ with $`d,b`$ polynomial, $`d(0)\ne0`$ and $`d(0)a=b(0)`$. Near zero the quotient $`b/d`$ is continuous and coincides with $`f`$ on the given set. A subset of $`\mathbb C`$ with countable complement is dense. $`\square`$
