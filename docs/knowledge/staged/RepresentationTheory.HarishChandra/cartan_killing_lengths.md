---
id: harish_chandra.cartan_killing_lengths
title: Killing lengths of real Cartan directions and complex coroots
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanKillingLengths
  declarations:
  - Langlands.HarishChandra.Jacquet.real_killing_length
  - Langlands.HarishChandra.Jacquet.coroot_length
---

# Killing lengths of real Cartan directions and complex coroots

**Lemma.** Let $`\mathfrak t`$ be a Cartan subalgebra of a
complex semisimple Lie algebra $`\mathfrak s`$, let $`\Phi`$ be
its root system and let $`\kappa`$ be the Killing form. For
$`H\in\mathfrak t`$ with all $`\beta(H)`$ real and some
$`\beta(H)\ne0`$ there is a real number $`d>0`$ with
$`\kappa(H,H)=d`$. For every coroot $`H_\alpha`$ there is a real
number $`d_\alpha>0`$ with

$$
 2\kappa(H_\alpha,Y)=d_\alpha\alpha(Y)
 \quad(Y\in\mathfrak t),\qquad
 d_\alpha=\kappa(H_\alpha,H_\alpha).
$$

**Proof.** On the Cartan, the trace of the square of the
adjoint action is $`\sum_{\beta\in\Phi}\beta(H)^2`$, a sum of
nonnegative real numbers with a strictly positive summand.
For $`H=H_\alpha`$ all the values are Cartan integers and
$`\alpha(H_\alpha)=2`$. The functional
$`\kappa(H_\alpha,-)`$ is proportional to $`\alpha`$ by the
definition of coroot. Evaluation at $`H_\alpha`$ gives the
stated factor. $`\square`$
