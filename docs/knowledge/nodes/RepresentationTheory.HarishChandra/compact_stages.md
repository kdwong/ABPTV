---
id: harish_chandra.compact_stages
title: Regular compact sections in two stages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_functions
- harish_chandra.compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactStages
  declarations:
  - Langlands.HarishChandra.Parabolic.compact_stages
  - Langlands.HarishChandra.Parabolic.separation_stages
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular compact sections in two stages

**Theorem.** Let $`C\xrightarrow{m}H\xrightarrow{i}K`$ be group
homomorphisms, where $`H,K`$ are complex affine groups and $`i`$ is
algebraic. Let $`V,U,E`$ be representations of $`K,H,C`$, respectively.
Suppose $`a\colon V\to U`$ and $`b\colon U\to E`$ are equivariant for
$`H`$ and $`C`$, respectively. If both maps have separating translates,
so does $`ba`$. If in addition every
[[node:harish_chandra.compact_realization|regular compact section]]
on $`K`$ with values in $`U`$ and on $`H`$ with values in $`E`$ occurs via
$`a`$ and $`b`$, respectively, then every such section on $`K`$ with values
in $`E`$ and covariance under $`C`$ occurs via $`ba`$.

**Proof.** If $`ba(kv)=0`$ for all $`k`$, then $`b(ha(kv))=ba(i(h)kv)=0`$
for all $`h,k`$. Hence $`a(kv)=0`$ for all $`k`$, so $`v=0`$.

Given a section $`f`$ for $`C`$ on $`K`$, let $`f_k(h)=f(i(h)k)`$. It is a
regular section on $`H`$. There is a unique $`u_k\in U`$ such that
$`b(hu_k)=f_k(h)`$ for all $`h`$. Thus $`u_{i(h)k}=hu_k`$. The function
$`k\mapsto f_k`$ is regular by [[node:harish_chandra.regular_functions|regularity
of right translates]] and restriction from $`K`$ to $`H`$. Compose with
a linear left inverse of the injection $`u\mapsto(h\mapsto b(hu))`$.
It follows that $`k\mapsto u_k`$ is regular. Taking $`v`$ with $`a(kv)=u_k`$
gives $`ba(kv)=f_k(1)=f(k)`$. $`\square`$
