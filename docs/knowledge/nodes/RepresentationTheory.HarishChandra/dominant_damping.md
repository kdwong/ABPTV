---
id: harish_chandra.dominant_damping
title: Moving a real part into the closed positive cone
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.iwasawa_expansion
- harish_chandra.regular_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.DominantDamping
  declarations:
  - Langlands.HarishChandra.Jacquet.dominant_damping
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Moving a real part into the closed positive cone

**Lemma.** Let $b_i$ be a finite family of regular functions that take real nonnegative values on $L$. Let $\lambda_i,\mu_i\in\mathbb C$ with $\operatorname{Re}\lambda_i>0$ for all $i$. Then for some integer $n\ge0$,
$$
 \operatorname{Re}\big((b_\mu+n b_\lambda)(k)\big)\ge0\qquad(k\in L).
$$

**Proof.** Choose $n$ at least the maximum of $0$ and the finitely many numbers $-\operatorname{Re}\mu_i/\operatorname{Re}\lambda_i$. Each summand has nonnegative real part. $\square$
