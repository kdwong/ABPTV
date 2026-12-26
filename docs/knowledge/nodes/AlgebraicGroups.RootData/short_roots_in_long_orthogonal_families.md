---
id: root_data.short_roots_in_long_orthogonal_families
title: Short roots in the planes of an orthogonal longer-root family
kind: proposition
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.root_systems
  - root_data.crystallographic_and_reduced
  - root_data.root_form_and_positive_definiteness
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.LongRootFamily
  declarations:
    - Langlands.RootData.exists_signed_half_sum_in_orthogonal_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Short roots in the planes of an orthogonal longer-root family

Let $`R`$ be a finite reduced crystallographic root system in a real
vector space $`V`$. Denote its canonical positive invariant form by
$`B`$, and put $`\ell(\xi)=B(\xi,\xi)`$. Let $`S\subseteq R`$
be an orthogonal family: $`B(u,v)=0`$ for all distinct $`u,v\in S`$.
Suppose that every root
is nonorthogonal to some member of $`S`$.

**Proposition.** Let $`\alpha\in R`$ satisfy
$`\ell(j)=2\ell(\alpha)`$ for every $`j\in S`$. There exist
distinct $`u,v\in S`$ and $`r,s\in\lbrace1,-1\rbrace`$ such that

$$
2\alpha=ru+sv.
$$

**Proof.** Choose $`u\in S`$ nonorthogonal to $`\alpha`$.
The Cartan-integer relations and the squared-length ratio give

$$
m=\langle\alpha,u^\vee\rangle\in\lbrace1,-1\rbrace,\qquad
\langle u,\alpha^\vee\rangle=2m.
$$

Put $`w=s_\alpha u=u-2m\alpha`$. Then
$`\langle w,u^\vee\rangle=2-2m^2=0`$. By hypothesis some
$`v\in S`$ is nonorthogonal to $`w`$. Necessarily $`v\ne u`$.
Orthogonality gives $`B(u,v)=0`$, so the reflection formula
implies $`B(\alpha,v)\ne0`$. Consequently
$`n=\langle\alpha,v^\vee\rangle\in\lbrace1,-1\rbrace`$.

Write $`a=\ell(\alpha)>0`$. The root-length and Cartan-integer
identities give

$$
B(u,u)=B(v,v)=2a,\qquad B(u,v)=0,\qquad
B(\alpha,u)=ma,\qquad B(\alpha,v)=na.
$$

Expansion of the square therefore gives

$$
B(2\alpha-mu-nv,2\alpha-mu-nv)=0.
$$

Positive definiteness on the root span implies
$`2\alpha=mu+nv`$, as required. $`\square`$
