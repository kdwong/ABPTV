---
id: unitary_shimura.staged_weights
title: The two Bruhat weight formulas
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.stage_exponent
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.StagedWeights
  declarations:
  - Langlands.RealCoveringGroups.innerWeights
  - Langlands.RealCoveringGroups.outerWeights
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.inner_strict
  - Langlands.RealCoveringGroups.outer_strict
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The two Bruhat weight formulas

**Definition.** Retain the notation $`P,b,J,R,\xi,x`$ of [[node:unitary_shimura.stage_exponent|the inequality in stages]], where $`P`$ is the root pairing and $`b`$ its base. Let $`\chi\in\mathbb C`$ and let $`\Delta:W\to\mathbb R`$ be a function on the Weyl group. For $`w\in W`$ let $`S_w`$ consist of

$$
 -\mathrm{Re}\chi-\Delta(w)+x(wv\xi)-x(\xi)-
 \sum_{j\in J} c_j x(wv\alpha_j)-\sum_{r\in R} d_r x(wr)
$$

where $`v`$ takes the positive roots of $`M`$ into $`R`$ and, for $`v\ne1`$, $`v^{-1}`$ makes some root of $`R`$ negative. The coefficients $`c_j,d_r`$ are nonnegative. For $`v=1`$ we require $`d_r x(r)>0`$ for some $`r\in R`$. This last condition records a positive normal degree after removal of the initial evaluation term.

For a family of sets $`E_w\subseteq\mathbb C`$, let $`S(E)`$ consist of

$$
 \mathrm{Re}\eta+\Delta(w)-e,\qquad wR\subseteq\Phi^+,\quad \eta\in E_w,\quad e\ge0.
$$

For the unnormalized contragredient weights in normalized induction the shift is $`\Delta(w)=-\rho_0(x)+\rho_L(w^{-1}x)`$.

**Proposition.** Under the positivity hypotheses on $`\xi`$ and $`x`$ one has $`S_w\subset(-\infty,-\mathrm{Re}\chi-\Delta(w))`$ for $`wR\subseteq\Phi^+`$. If every $`\eta\in E_w`$ satisfies the same bound on its real part for these $`w`$, then $`S(E)\subset(-\infty,-\mathrm{Re}\chi)`$.

**Proof.** The first inclusion is the strict inequality in stages with final correction zero. For the second inclusion add $`\Delta(w)`$ and subtract $`e\ge0`$. $`\square`$
