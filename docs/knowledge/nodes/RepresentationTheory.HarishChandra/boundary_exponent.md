---
id: harish_chandra.boundary_exponent
title: Ordinary exponent comparison on a face
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_quotient_spectrum
- harish_chandra.pencil_eigenform
- harish_chandra.lower_ray_limit
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.BoundaryExponent
  declarations:
  - Langlands.HarishChandra.Jacquet.boundary_exponent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Ordinary exponent comparison on a face

**Proposition.** Let $`A,B`$ be commuting operators on $`V`$ preserving a finite codimensional space $`U`$ and let $`C,D`$ be commuting operators on $`W`$ preserving a finite codimensional space $`L`$. For every real $`t>0`$ assume that each ordinary weight $`\lambda`$ of $`A+tB`$ on $`V/U`$ gives an ordinary weight in $`\lambda-\mathbb R_{\ge0}`$ of $`C+tD`$ on $`W/L`$. Then the same assertion holds for $`t=0`$. Ordinary weights are tested by nonzero eigenforms.

**Proof.** Extend a weight $`\chi`$ of $`A`$ to a simultaneous weight $`(\chi,\delta)`$ for $`A,B`$. For every $`t>0`$, the hypothesis and the joint eigenform lemma provide a simultaneous weight $`(\mu,\eta)`$ for $`C,D`$ with $`\mu+t\eta\in\chi+t\delta-\mathbb R_{\ge0}`$. These pairs form a finite set, since each coordinate belongs to the ordinary spectrum of an operator on a finite dimensional quotient. The lower ray specialization lemma gives the conclusion. $`\square`$
