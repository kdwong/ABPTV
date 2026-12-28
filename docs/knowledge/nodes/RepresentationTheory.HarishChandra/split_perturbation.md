---
id: harish_chandra.split_perturbation
title: Centralizers under a small split perturbation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitPerturbation
  declarations:
  - Langlands.HarishChandra.Jacquet.commute_of_weights
  - Langlands.HarishChandra.Jacquet.eventually_commute
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Centralizers under a small split perturbation

**Lemma.** Suppose the reductive Lie algebra $`\mathfrak g`$ has
a finite spanning family $`X_i`$ of joint eigenvectors for
$`\mathrm{ad}a`$ and $`\mathrm{ad}H`$ of eigenvalues
$`\alpha_i,\beta_i`$. If $`\beta_i+t\alpha_i\ne0`$ whenever
$`\alpha_i\ne0`$, every element commuting with $`H+ta`$ commutes
with $`a`$. The hypothesis holds for all sufficiently small real $`t>0`$.

**Proof.** If $`[y,H+ta]=0`$, invariance of the Killing form gives
$`(\beta_i+t\alpha_i)\kappa(y,X_i)=0`$. Consequently
$`\kappa([y,a],X_i)=\alpha_i\kappa(y,X_i)=0`$ for every $`i`$.
The derived ideal is separated by the Killing form. Finally,
each $`i`$ with $`\alpha_i\ne0`$ excludes at most one value of $`t`$.
$`\square`$
