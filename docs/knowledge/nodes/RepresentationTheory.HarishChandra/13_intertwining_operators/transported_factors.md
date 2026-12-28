---
id: unitary_shimura.transported_factors
title: Parabolic strings and Weyl representatives
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.intertwiner_transport
- unitary_shimura.rank_one_construction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.TransportedFactors
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.transport_string
  - Langlands.RealCoveringGroups.StandardIntegral.transport_word
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Parabolic strings and Weyl representatives

**Proposition.** Let $`(V_u)`$ and $`(V'_u)`$ be two realizations of the
same family of modules. Fix isomorphisms $`a_u\colon V_u\to V'_u`$ and
scalars $`c(u,v)`$. For each adjacent step put

$$
 A'_{v,u}=c(u,v)a_v A_{v,u}a_u^{-1}.
$$

Suppose $`d(u_0)=1`$ and $`d(v)=c(u,v)d(u)`$ at the successive steps of a
parabolic string from $`u_0`$ to $`w`$. The corresponding product in the
second realization is $`d(w)a_w T a_{u_0}^{-1}`$, where $`T`$ is the
product in the first. For a Weyl group it suffices to impose this
relation whenever $`v=s_i u`$ and $`u^{-1}\alpha_i`$ is positive. The
formula then holds for every reduced expression for $`w`$.

**Proof.** For a string of length zero the product is the identity.
Appending an adjacent step cancels the intermediate isomorphism by
[[node:harish_chandra.intertwiner_transport|the change of realization formula]]
and replaces $`d(u)`$ by $`c(u,v)d(u)`$. In a reduced expression the
positivity condition holds at every step. $`\square`$

**Remark.** If the isomorphisms are given by Weyl representatives, fix
one at each endpoint and use $`a_va_u^{-1}`$ for the associated change
of realization. A choice of representatives forming a homomorphism is
unnecessary. When $`d(w)\ne0`$, the greatest proper kernel and the simple
image pass to the transported product.
