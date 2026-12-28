---
id: harish_chandra.compact_lower_ray
title: Ordinary exponents of the finite contragredient from a compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.frame_lower_ray
- harish_chandra.compact_real_form
- harish_chandra.average_transpose
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.CompactLowerRay
  declarations:
  - Langlands.HarishChandra.Jacquet.compact_lower_ray
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary exponents of the finite contragredient from a compact realization

Let $`(\rho,\sigma)`$ be an algebraic $`(\mathfrak g,K)`$-module $`V`$. Let $`q`$ be a nonzero linear form with $`q\sigma(a)=\chi q`$. Choose a finite family $`X_i`$ with $`[a,X_i]=-\alpha_i X_i`$, $`\alpha_i\ge0`$. Suppose the $`X_i`$ of strictly negative weight span the image of a finite-dimensional nilpotent Lie algebra $`\mathfrak n`$ and $`V^\vee`$ is finitely generated over $`\mathfrak n`$. Use a compact real form of $`K`$. Suppose that for some regular $`d`$ with $`d(1)=1`$, the map

$$
 F_v(k)=d(k)q(\rho(k^{-1})v)
$$

realizes the regular frame conditions for $`A=\sigma(a)-\chi`$ and $`B_i=\sigma(X_i)`$.

**Theorem.** The ordinary quotient $`V^\vee/\mathfrak n V^\vee`$ has a nonzero linear form of weight $`\chi-t`$ for $`-a`$, with $`t\ge0`$.

**Proof.** Take $`j:V^\vee\hookrightarrow V^*`$ to be inclusion. The weighted averages belong to the finite contragredient. The action of $`-a`$ on this dual is precomposition with $`\sigma(a)`$ and the action of $`X_i`$ is negative precomposition with $`B_i`$. The bracket equation gives $`B_i A=(A+\alpha_i)B_i`$. Invariance of the compact mean under invariant derivatives and the comparison theorem for a regular frame prove the assertion. $`\square`$
