---
id: harish_chandra.lower_ray_limit
title: Specialization of a lower ray for a finite set of weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_quotient_spectrum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.LowerRayLimit
  declarations:
  - Langlands.HarishChandra.Jacquet.lower_ray_limit
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Specialization of a lower ray for a finite set of weights

**Lemma.** Let $`S\subset\mathbb C^2`$ be finite, let $`\chi,\delta\in\mathbb C`$, and suppose that for every $`t>0`$ there is a pair $`(\mu,\eta)\in S`$ with $`\mu+t\eta\in\chi+t\delta-\mathbb R_{\ge0}`$. Then $`\mu\in\chi-\mathbb R_{\ge0}`$ for some $`(\mu,\eta)\in S`$.

**Proof.** For each pair the condition is the vanishing of the imaginary part of $`\chi+t\delta-\mu-t\eta`$ together with nonnegativity of its real part. It holds on a closed subset of the real line. The finite union of these closed sets contains every positive $`t`$, hence contains zero. $`\square`$
