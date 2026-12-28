---
id: harish_chandra.resolvent_dense
title: The range of a positive resolvent denominator
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_bound
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventDense
  declarations:
  - Langlands.HarishChandra.Jacquet.resolvent_improve
  - Langlands.HarishChandra.Jacquet.resolvent_eigen_zero
  - Langlands.HarishChandra.Jacquet.resolvent_dense
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The range of a positive resolvent denominator

Let $`V`$ be a complex vector space, let $`p`$ be a seminorm, and let $`A`$ be an endomorphism such that

$$
 p(v)\le p(v+hAv)\quad(h\ge0),\qquad
 \lim_{n\to\infty}(R/n)^n p(A^nv)=0
$$

for every $`v`$, with a common $`R>0`$.

**Proposition.** For every $`t>0`$ the subspace $`(1+tA)V`$ is dense for $`p`$. More precisely, a $`p`$-bounded linear form bounded in modulus by $`\varepsilon p`$ on this subspace satisfies the same bound on $`V`$.

**Proof.** Suppose first $`\ell A=-r\ell`$ with $`r>0`$ and $`|\ell|\le Cp`$. For $`n\ge2`$ take $`h=R/(4n)`$ and apply the two polynomial estimates at degree $`n-1`$ and power $`n`$. They give

$$
 (1+Rr/4)|\ell(v)|\le C\left(p(v)+(R/n)^np(A^nv)\right).
$$

Letting $`n`$ tend to infinity improves the bound by the fixed factor $`(1+Rr/4)^{-1}<1`$. Iterating gives $`\ell=0`$. By the Hahn–Banach theorem the restriction of the given form to $`(1+tA)V`$ extends to $`V`$ with bound $`\varepsilon p`$. The difference is a $`p`$-bounded eigenform with eigenvalue $`-1/t`$ and therefore vanishes. $`\square`$
