---
id: harish_chandra.invariant_moments
title: Vanishing moments of the difference of two translates
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_mean_invariance
- harish_chandra.compact_real_form
- harish_chandra.moment_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.InvariantMoments
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.invariant_moments
  - Langlands.HarishChandra.Jacquet.CompactRealForm.no_positive_difference
---

# Vanishing moments of the difference of two translates

**Proposition.** Let $`U`$ be a compact real form of $`K`$ with
Haar probability $`\mu`$. Suppose $`z\in K`$ and $`p\in\mathbb C[K]`$
satisfy $`p(zx)=p(x)`$ for all $`x\in K`$, and $`p`$ is real on $`U`$.
For $`f\in\mathbb C[K]`$ put
$`F(u)=\mathrm{Re}(f(zu)-f(u))`$. For every real
$`\delta,B`$, $`B\ne0`$, and every integer $`n\ge0`$,

$$
\int_U F(u)\left(1+\frac{\delta-p(u)}{B}\right)^n d\mu(u)=0.
$$

If $`p\ge0`$ on $`U`$ and $`p(1)=0`$, then $`F+p`$ cannot be strictly
positive on all of $`U`$.

**Proof.** Put $`w=1+(\delta-p)/B`$. This is a regular function
invariant under left multiplication by $`z`$. The compact mean
of the regular function $`fw^n`$ is unchanged by that translation.
Subtract and take real parts to obtain the integral identity.
Apply the preceding moment test to obtain the last assertion.
$`\square`$
