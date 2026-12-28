---
id: unitary_shimura.induced_sections
title: Extension of the evaluation of an algebraic induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.real_extension
- harish_chandra.compact_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.InducedSections
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.induced_sections
  - Langlands.RealCoveringGroups.Iwasawa.separates_sections
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Extension of the evaluation of an algebraic induction

Use [[node:unitary_shimura.real_extension|the real Iwasawa factorization]]
$`g=i(p(g))j(k(g))`$. Let $`H\to K`$ be the inclusion of the compact
Levi and $`u:K_0\to K`$ the compact real form map. Let $`V`$ be a rational
$`K`$-module, $`E`$ an $`H`$-module, $`q:V\to E`$ an $`H`$-intertwiner
for the restricted action, and $`a:E\to S`$ a linear map. Suppose that
whenever $`i(y)=j(r)`$, there is $`h\in H`$ mapping to $`u(r)`$ such that
$`\sigma(y)a(x)=a(hx)`$ for every $`x\in E`$.

**Proposition.** There is a unique linear family of real parabolic
sections $`\Phi_v`$ with compact restriction $`a(q(u(r)v))`$. For every
$`g\in G_0`$ the value is $`\sigma(p(g))a(q(u(k(g))v))`$.
If $`a`$ is injective, $`u(K_0)`$ is Zariski dense in $`K`$ and the
$`K`$-translates of $`q`$ separate vectors, then $`\Phi`$ is injective.

**Proof.** The intersection hypothesis and $`H`$-equivariance of $`q`$
give $`\sigma(y)a(q(v))=a(q(u(r)v))`$. The extension proposition gives
existence and uniqueness. If $`\Phi_v=0`$, then $`q(u(r)v)=0`$ for every
$`r`$. Applying arbitrary linear functionals on $`E`$ gives regular
functions on $`K`$ vanishing on a Zariski dense subset, hence vanishing
identically. Linear functionals separate vectors in $`E`$ and the
translates of $`q`$ separate vectors of $`V`$, so $`v=0`$. $`\square`$
