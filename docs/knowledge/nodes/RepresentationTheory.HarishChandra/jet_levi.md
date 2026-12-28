---
id: harish_chandra.jet_levi
title: Infinitesimal covariance of the formal evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_precomposition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetLevi
  declarations:
  - Langlands.HarishChandra.Jet.evaluation_trace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal covariance of the formal evaluation

Under the hypotheses for precomposition, choose dual families for
$`B`$ and assume $`\mathfrak u`$ is finite dimensional and unimodular.
Set $`D^0=D`$, $`D^1=D'`$ and let $`A_j`$ on $`V`$, $`C_j`$ on $`E`$ satisfy
$`q A_j=C_j q`$ and $`[A_j,D_X^j]=D^j_{yX}`$ for a derivation $`y`$.
Use the coefficients $`q_n`$ of the nilradical solution.

**Theorem.** One has

$$
 q_n A_0+q_{n+1}(A_1-A_0)
 =(C_0+\mathrm{tr}(y))q_n+(C_1-C_0)q_{n+1}.
$$

**Proof.** The operators $`R^j u=u A_j-C_j u`$ annihilate $`q`$ and
satisfy $`R^j S_X^j=S_X^j R^j-S_{yX}^j`$ by the bracket assumption.
The result is the trace shift for the affine action on linear maps.
$`\square`$
