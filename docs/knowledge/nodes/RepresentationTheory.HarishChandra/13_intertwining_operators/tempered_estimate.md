---
id: unitary_shimura.tempered_estimate
title: Uniform majorants for tempered induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.levi_estimate
- unitary_shimura.iwasawa_bounds
- unitary_shimura.tempered_domination
- unitary_shimura.scalar_convergence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.TemperedEstimate
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.tempered_estimate
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Uniform majorants for tempered induction

**Theorem.** Retain the notation of the
[[node:unitary_shimura.levi_estimate|weak inequality]]. Assume $`du`$
is finite and $`N`$ has a $`\sigma`$-finite measure $`\mu`$. The map
$`(u,n)\mapsto un`$ is measurable, each $`u`$ preserves $`\mu`$ and $`1n=n`$.
Suppose $`H_i`$ and $`W`$ are measurable, $`\rho_i>0`$, $`\nu_i\ge0`$ and

$$
  H_i(un)\le H_i(u c_t n)\le0\qquad(t\ge0),\qquad
  0\le W\le A(1-L)^d,\quad A\ge0,\quad d\in\mathbb N.
$$

Assume that $`e^{(\rho+\delta\nu)H}`$ is integrable on $`N`$ for every
$`0<\delta\le1`$. If $`b_t(n)`$ satisfies the weak inequality with
$`n'=c_t n`$ and a fixed $`C\ge0`$ almost everywhere for each sufficiently
large $`t`$, there is an integrable function $`f`$ such that
$`|b_t(n)|\le f(n)`$ almost everywhere for each sufficiently large $`t`$.

**Proof.** Taking $`u=1`$ gives $`L=\nu H\le0`$. The polynomial estimate
and [[node:unitary_shimura.scalar_convergence|absorption of the weight]]
give the required weighted scalar integrals. Apply the compact Levi
integral formula followed by
[[node:unitary_shimura.tempered_domination|uniform domination]].
$`\square`$

The scalar hypothesis follows from the rank one coordinate calculation
when its hypotheses are satisfied for $`\rho+\delta\nu`$. The separate
weak inequality concerns coefficients of the inducing representation.
The argument applies to every inducing representation satisfying
this bound.
