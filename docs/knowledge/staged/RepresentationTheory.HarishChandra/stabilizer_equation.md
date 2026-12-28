---
id: harish_chandra.stabilizer_equation
title: A regular nonnegative equation for a compact stabilizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_form
- harish_chandra.inverse_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.StabilizerEquation
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.stabilizer_equation
---

# A regular nonnegative equation for a compact stabilizer

**Lemma.** Let $`\rho`$ be a rational representation of $`K`$ in
$`V`$, let $`v\in V`$, and suppose a conjugate-linear map
$`\sigma:V\to V`$ fixes every $`\rho(u^{-1})v`$ for $`u`$ in the
compact form $`U`$. Let $`z\in K`$ fix $`v`$. At each $`k\in U`$
with $`\rho(k)v\ne v`$ there exists a regular function $`p`$ on
$`K`$ with

$$
p(zx)=p(x)\quad(x\in K),\qquad p(1)=0,\qquad
p(U)\subseteq\mathbb R_{\ge0},\qquad p(k)>0.
$$

**Proof.** Choose $`\ell\in V^*`$ nonzero on
$`\rho(k^{-1})v-v`$ and put
$`\ell'(X)=\overline{\ell(\sigma X)}`$. These are complex
linear forms. For $`\lambda=\ell,\ell'`$ the regular functions
$`b_\lambda(x)=\lambda(\rho(x^{-1})v-v)`$ are invariant under
left multiplication by $`z`$ and vanish at $`1`$. On $`U`$ they are
complex conjugates of one another. Take $`p=b_\ell b_{\ell'}`$.
$`\square`$
