---
id: harish_chandra.torsion_weight
title: From generalized torsion weights to ordinary exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_torsion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.TorsionWeight
  declarations:
  - Langlands.HarishChandra.Jacquet.ordinary_of_torsion
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# From generalized torsion weights to ordinary exponents

**Proposition.** Let $`A`$ be a complex-linear endomorphism of $`E`$ and let $`\mathcal N`$ be a set of endomorphisms with $`[A,Y]=c_Y Y`$ for real $`c_Y\ge0`$. If $`0\ne f`$ is a generalized eigenvector of $`-A^t`$ of weight $`\mu`$ in the $`\mathcal N`$-torsion of the algebraic dual, there is a nonzero form $`g`$ with $`g(\mathcal N E)=0`$ and $`g A=\eta g`$ for some $`\eta`$ with $`\mathrm{Re}\eta\le-\mathrm{Re}\mu`$.

**Proof.** If some $`fY`$ is nonzero, replace $`f`$ by it. This reduces the order of nilpotence and shifts $`\mu`$ to $`\mu+c_Y`$, since $`(-A^t-\mu-c_Y)(fY)=((-A^t-\mu)f)Y`$. Thus one reaches a form killing $`\mathcal N E`$. This subspace of forms is $`-A^t`$-stable. Taking the last nonzero term under successive applications of the shifted operator yields an eigenvector. Negate the resulting eigenvalue for the ordinary convention. $`\square`$
