---
id: unitary_shimura.split_radical_reflection
title: Reflection of the positive radical into the negative radical
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.reversing_split
- harish_chandra.one_sided_spectrum
- unitary_shimura.restricted_interior
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitRadicalReflection
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.reflect_radical
---

# Reflection of the positive radical into the negative radical

**Proposition.** Assume that $`N`$ and $`M`$ consist of vectors of
positive and negative restricted weights, respectively. Suppose
$`\mathfrak g=\langle M\rangle+\mathfrak a_{\mathbb C}+\mathfrak k`$
and a linear map $`\theta`$ fixes $`\mathfrak k`$ and anticommutes
with $`\mathrm{ad}A(x)`$ for all $`x`$. Then
$`\theta\langle N\rangle\subseteq\langle M\rangle`$.

**Proof.** Choose an interior $`x`$. Every vector of $`M`$ has negative
weight on $`x`$ and the split Cartan centralizes $`A(x)`$. By the
one-sided spectral lemma, $`\langle M\rangle`$ is the full negative
spectral subspace. Anticommutation sends each generator of $`N`$ into
a negative eigenspace. Extend by linearity. $`\square`$
