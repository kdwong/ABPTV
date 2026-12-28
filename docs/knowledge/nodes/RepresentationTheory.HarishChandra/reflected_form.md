---
id: harish_chandra.reflected_form
title: Evaluation after conjugation of a minimal parabolic
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_weight
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ReflectedForm
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.reflected_form
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation after conjugation of a minimal parabolic

Let $`k\in K`$ carry $`\mathfrak u`$ into the nilradical of a minimal parabolic $`P'`$ and satisfy $`\mathrm{Ad}(k)H_y=H_{sy}`$. Assume that the inducing module $`T`$ has trivial split action, and that $`\rho_{P'}`$ vanishes on the nilradical.

**Theorem.** If $`V`$ admits a nonzero $`(\mathfrak g,K)`$-map $`F`$ to $`I_{P'}(T,\nu)`$, then $`y\mapsto(\nu+\rho_{P'})(H_{sy})`$ is an ordinary weight of $`V/\mathfrak u V`$.

**Proof.** If evaluation at the identity killed $`F(V)`$, separation by the compact translates of evaluation would give $`F=0`$. Thus there is a linear form $`\ell`$ on $`T`$ for which $`\ell\mathrm{ev}_1 F\rho(k)`$ is nonzero. The two conjugation identities and the transformation law of the induced representation give the assertion. $`\square`$
