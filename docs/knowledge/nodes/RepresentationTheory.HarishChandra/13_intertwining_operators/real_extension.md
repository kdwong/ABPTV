---
id: unitary_shimura.real_extension
title: Real parabolic sections from their compact restrictions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.translated_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RealExtension
  declarations:
  - Langlands.RealCoveringGroups.Iwasawa.extend
  - Langlands.RealCoveringGroups.Iwasawa.extend_apply
  - Langlands.RealCoveringGroups.Iwasawa.extend_compact
  - Langlands.RealCoveringGroups.Iwasawa.extend_unique
  - Langlands.RealCoveringGroups.Iwasawa.extend_translate
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Real parabolic sections from their compact restrictions

Fix homomorphisms $`i:P_0\to G_0`$ and $`j:K_0\to G_0`$ and factorizations
$`g=i(p(g))j(k(g))`$ for every $`g\in G_0`$. Let $`\sigma,\rho`$ be
representations of $`P_0,K_0`$ on $`S,V`$ respectively. Suppose $`q:V\to S`$
is linear and satisfies

$$
 i(y)=j(r)\quad\Longrightarrow\quad
 \sigma(y)q(v)=q(\rho(r)v)\qquad(v\in V).
$$

**Proposition.** There is a unique linear map from $`V`$ to the space
of left $`P_0`$-equivariant functions on $`G_0`$ with compact restriction
$`\Phi_v(j(r))=q(\rho(r)v)`$. It is given by

$$
 \Phi_v(g)=\sigma(p(g))q(\rho(k(g))v).
$$

In particular it is independent of the factors, and
$`\Phi_{\rho(r)v}(g)=\Phi_v(gj(r))`$.

**Proof.** If $`i(y)j(r)=i(y')j(r')`$, then
$`i(y'^{-1}y)=j(r'r^{-1})`$. The hypothesis implies
$`\sigma(y)q(\rho(r)v)=\sigma(y')q(\rho(r')v)`$.
Thus the formula has the same value in every factorization.
Multiplying the first factor on the left gives parabolic equivariance.
Setting the first factor equal to $`1`$ gives compact restriction, and
multiplying the second factor on the right gives the last identity.
Linearity is immediate. The two transformation laws give the displayed
formula for any extension, hence uniqueness. $`\square`$
